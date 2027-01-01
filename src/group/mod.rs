//! Atomic validate-first, mutate-last Sans-I/O `Group<P: CryptoProvider>` state machine.

mod external;
mod incoming;
mod outbound;
mod resumption;
mod select;

pub use external::{CredentialMatcher, ExternalCommitOptions};
pub use incoming::{ProcessMessageOptions, ReceivedMessage};
pub use outbound::CommitOptions;

use core::marker::PhantomData;
use std::sync::{Arc, OnceLock};
use rand_core::CryptoRng;

use crate::codec::{Decode, Encode};
use crate::commit::{
    KeyPackageSecrets, create_key_package, make_group_info_cached, process_welcome,
};
use crate::crypto::{CryptoProvider, ExpandedSigKey, sign_with_label};
use crate::extensions::{
    ExtensionSite, check_leaf_capabilities, check_leaf_supports_context, validate_extensions,
};
use crate::framing::{MlsMessage, MlsMessageBody};
use crate::hpke;
use crate::key_schedule::{
    ActiveEpochSecrets, EpochSecrets, compute_confirmation_tag, compute_interim_transcript_hash,
};
use crate::proposals::{PendingProposal, Proposal, ProposalQueue, ReInitProposal};
use crate::secret_tree::{RatchetLimits, SecretTree};
use crate::snapshot::{
    MAX_FORWARD_GAP_LIMIT, MAX_PAST_EPOCHS_LIMIT, MAX_SKIPPED_KEYS_LIMIT, PastEpochMember,
    PastEpochState, SnapshotData, SnapshotView, decode_snapshot_boxed_verified_with_aad,
    decode_snapshot_boxed_with_aad, encode_snapshot_view_with_aad,
};
use crate::tree::{PrivateTreeKeys, RatchetTree};
use crate::types::{
    Capabilities, CipherSuite, Credential, Error, Extension, GroupContext, KeyPackage, LeafNode,
    LeafNodeSource, Lifetime, PreSharedKeyId, ProtocolVersion, Result, SecretArray, SecretBytes,
    Sender, Welcome,
};

/// Configuration for a `Group`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GroupConfig {
    pub ratchet_limits: RatchetLimits,
    pub max_past_epochs: usize,
    /// Block-multiple padding size for outbound `PrivateMessage` plaintext (RFC 9420 §15.1):
    /// `0` disables padding; `N > 0` pads `PrivateMessageContent` to a multiple of `N` bytes.
    pub padding_size: usize,
    /// Whether unauthenticated `Sender::NewMemberProposal` (`Add`) proposals are accepted.
    /// Defaults to `false` so outsiders cannot queue or inject proposals without explicit host opt-in.
    pub allow_new_member_proposals: bool,
    /// Optional maximum allowed `LeafNode` lifetime span (`not_after - not_before`, RFC 9420 §7.2, F-30).
    /// Enforced on group creation, inbound/outbound `Add` proposals, `Add`s inside Commits, and
    /// leaves in Welcome / ExternalCommit trees (peers must agree on compatible limits so stricter
    /// limits do not diverge on Commits). Not serialized in Snapshot v2; re-apply after `restore*`
    /// with `Group::set_max_leaf_lifetime`.
    pub max_leaf_lifetime: Option<u64>,
}

impl Default for GroupConfig {
    fn default() -> Self {
        Self {
            ratchet_limits: RatchetLimits::default(),
            max_past_epochs: 2,
            padding_size: 0,
            allow_new_member_proposals: false,
            max_leaf_lifetime: None,
        }
    }
}

impl GroupConfig {
    /// Validate that configuration bounds fit Snapshot restore & wire framing limits.
    pub fn validate(&self) -> Result<()> {
        if self.ratchet_limits.max_skipped_keys > MAX_SKIPPED_KEYS_LIMIT
            || self.max_past_epochs > MAX_PAST_EPOCHS_LIMIT
            || self.ratchet_limits.max_forward_app > MAX_FORWARD_GAP_LIMIT
            || self.ratchet_limits.max_forward_handshake > MAX_FORWARD_GAP_LIMIT
            || self.padding_size > crate::codec::DEFAULT_MAX_OPAQUE / 16
        {
            return Err(Error::LimitExceeded);
        }
        Ok(())
    }
}

/// Before/after view of a single leaf slot changed by a `StagedCommit`, enabling host policy
/// inspection of credentials, signature keys, extensions, and external resync targets BEFORE merge.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeafChange {
    pub leaf_index: u32,
    pub old_leaf: Option<LeafNode>,
    pub new_leaf: Option<LeafNode>,
}

/// Output of `create_commit` / `create_private_commit` / incoming Commit processing.
/// - For public commits, live `Group` state is NOT mutated until `merge_staged_commit` is called.
/// - For private commits (`as_private = true`), staging advances the local outbound handshake send
///   ratchet and bumps `revision` by 1 so the emitted ciphertext's generation/nonce is never reused;
///   epoch state still does NOT advance until `merge_staged_commit` is called.
///
/// Exposes full commit metadata so applications can inspect committer identity, signature key,
/// external flag, AAD, extensions, PSKs, leaf/credential/key changes, and skipped pending proposal
/// refs BEFORE merging.
/// Note: when `self_removed()` is true, the removed member cannot verify the next epoch's
/// `confirmation_tag`; merging it transitions the local `Group` into the terminal `is_evicted()` state.
pub struct StagedCommit<P: CryptoProvider> {
    pub sender: Sender,
    pub is_external: bool,
    pub authenticated_data: Vec<u8>,
    pub committer_credential: Option<Credential>,
    pub committer_signature_key: Option<Vec<u8>>,
    pub commit_message: Option<Vec<u8>>,
    pub welcome: Option<Vec<u8>>,
    pub group_info: Option<Vec<u8>>,
    pub added_leaves: Vec<u32>,
    pub removed_leaves: Vec<u32>,
    pub updated_leaves: Vec<u32>,
    pub leaf_changes: Vec<LeafChange>,
    pub skipped_proposal_refs: Vec<Vec<u8>>,
    pub new_extensions: Vec<Extension>,
    pub psks: Vec<PreSharedKeyId>,
    pub ephemerals: Vec<(u16, Vec<u8>)>,
    pub reinit: Option<ReInitProposal>,
    pub(crate) base_own_leaf: u32,
    pub(crate) base_group_id: Vec<u8>,
    pub(crate) base_epoch: u64,
    pub(crate) base_tree_hash: Vec<u8>,
    pub(crate) base_interim_transcript_hash: Vec<u8>,
    pub(crate) next_group: Option<Box<Group<P>>>,
}

impl<P: CryptoProvider> StagedCommit<P> {
    pub fn self_removed(&self) -> bool {
        self.next_group.is_none()
    }
}

/// Result of processing an incoming `MLSMessage`.
pub enum ProcessedMessage<P: CryptoProvider> {
    Application {
        sender_leaf: u32,
        epoch: u64,
        authenticated_data: Vec<u8>,
        plaintext: Vec<u8>,
    },
    Proposal {
        sender: Sender,
        reference: Vec<u8>,
        proposal: Proposal,
    },
    StagedCommit(Box<StagedCommit<P>>),
}

/// Atomic, Sans-I/O MLS Group state machine.
pub struct Group<P: CryptoProvider> {
    pub(crate) suite: CipherSuite,
    pub(crate) own_leaf: u32,
    pub(crate) revision: u64,
    pub(crate) suspended: bool,
    pub(crate) evicted: bool,
    pub(crate) config: GroupConfig,
    pub(crate) group_context: Arc<GroupContext>,
    pub(crate) group_context_bytes: Arc<[u8]>,
    pub(crate) interim_transcript_hash: Vec<u8>,
    pub(crate) tree: Arc<RatchetTree>,
    pub(crate) epoch_secrets: ActiveEpochSecrets,
    pub(crate) secret_tree: SecretTree,
    pub(crate) sig_seed: SecretArray<32>,
    pub(crate) cached_sig_key: Arc<OnceLock<ExpandedSigKey>>,
    pub(crate) private_keys: PrivateTreeKeys,
    pub(crate) queue: ProposalQueue,
    pub(crate) past_epochs: Vec<PastEpochState>,
    pub(crate) suspended_reinit: Option<ReInitProposal>,
    pub(crate) unknown_optional_tlvs: Vec<(u16, Vec<u8>)>,
    pub(crate) _provider: PhantomData<P>,
}

impl<P: CryptoProvider> Clone for Group<P> {
    fn clone(&self) -> Self {
        Self {
            suite: self.suite,
            own_leaf: self.own_leaf,
            revision: self.revision,
            suspended: self.suspended,
            evicted: self.evicted,
            config: self.config,
            group_context: self.group_context.clone(),
            group_context_bytes: self.group_context_bytes.clone(),
            interim_transcript_hash: self.interim_transcript_hash.clone(),
            tree: self.tree.clone(),
            epoch_secrets: self.epoch_secrets.clone(),
            secret_tree: self.secret_tree.clone(),
            sig_seed: self.sig_seed.clone(),
            cached_sig_key: self.cached_sig_key.clone(),
            private_keys: self.private_keys.clone(),
            queue: self.queue.clone(),
            past_epochs: self.past_epochs.clone(),
            suspended_reinit: self.suspended_reinit.clone(),
            unknown_optional_tlvs: self.unknown_optional_tlvs.clone(),
            _provider: PhantomData,
        }
    }
}

impl<P: CryptoProvider> Group<P> {
    /// Generate a signed `KeyPackage` and its secret keys.
    #[allow(clippy::too_many_arguments)]
    pub fn create_key_package(
        suite: CipherSuite,
        credential: Credential,
        sig_seed: &[u8; 32],
        capabilities: Capabilities,
        lifetime: Lifetime,
        leaf_extensions: Vec<Extension>,
        kp_extensions: Vec<Extension>,
        rng: &mut impl CryptoRng,
    ) -> Result<(KeyPackage, KeyPackageSecrets)> {
        create_key_package::<P>(
            suite,
            credential,
            sig_seed,
            capabilities,
            lifetime,
            leaf_extensions,
            kp_extensions,
            rng,
        )
    }

    /// Create a new 1-member MLS group at epoch 0.
    #[allow(clippy::too_many_arguments)]
    pub fn create(
        suite: CipherSuite,
        group_id: Vec<u8>,
        credential: Credential,
        sig_seed: &[u8; 32],
        capabilities: Capabilities,
        lifetime: Lifetime,
        leaf_extensions: Vec<Extension>,
        group_extensions: Vec<Extension>,
        config: GroupConfig,
        rng: &mut impl CryptoRng,
    ) -> Result<Self> {
        if group_id.is_empty() {
            return Err(Error::GroupIdMismatch);
        }
        if lifetime.not_after <= lifetime.not_before {
            return Err(Error::ExpiredLifetime);
        }
        if let Some(max_lt) = config.max_leaf_lifetime
            && lifetime.not_after.saturating_sub(lifetime.not_before) > max_lt
        {
            return Err(Error::ExpiredLifetime);
        }
        config.validate()?;
        validate_extensions(&group_extensions, ExtensionSite::GroupContext)?;
        validate_extensions(&leaf_extensions, ExtensionSite::LeafNode)?;
        for ext_sender in crate::commit::parse_external_senders(&group_extensions)? {
            P::validate_sig_key(suite, &ext_sender.signature_key)?;
        }

        let mut leaf_ikm = SecretArray::<32>::zeroed();
        rng.fill_bytes(leaf_ikm.as_mut_array());
        let (leaf_sk, leaf_pk) = hpke::derive_key_pair::<P>(suite, leaf_ikm.as_slice())?;
        let sig_pk = P::sig_public_key(suite, sig_seed);

        let mut leaf = LeafNode {
            encryption_key: leaf_pk,
            signature_key: sig_pk,
            credential,
            capabilities,
            leaf_node_source: LeafNodeSource::KeyPackage(lifetime),
            extensions: leaf_extensions,
            signature: Vec::new(),
        };
        check_leaf_capabilities(suite, &leaf)?;
        check_leaf_supports_context(&group_extensions, &leaf)?;
        let tbs = leaf.encode_tbs(None, None)?;
        leaf.signature = sign_with_label::<P>(suite, sig_seed, b"LeafNodeTBS", &tbs, rng)?;

        let mut tree = RatchetTree::new_single(leaf);
        let tree_hash = tree.compute_and_cache_tree_hash::<P>(suite)?;
        let group_context = GroupContext {
            version: ProtocolVersion::Mls10,
            cipher_suite: suite,
            group_id,
            epoch: 0,
            tree_hash,
            confirmed_transcript_hash: Vec::new(),
            extensions: group_extensions,
        };
        let gc_bytes = group_context.to_bytes()?;
        let mut init_secret = SecretBytes::zeroed(suite.hash_len());
        rng.fill_bytes(init_secret.as_mut_slice());
        let zero = vec![0u8; suite.hash_len()];
        let epoch_secrets_full =
            EpochSecrets::derive::<P>(suite, init_secret.as_slice(), &zero, &zero, &gc_bytes)?;
        let confirmation_tag = compute_confirmation_tag::<P>(
            suite,
            epoch_secrets_full.confirmation_key.as_slice(),
            &[],
        )?;
        let interim_transcript_hash =
            compute_interim_transcript_hash::<P>(suite, &[], &confirmation_tag)?;
        let (epoch_secrets, secret_tree) =
            epoch_secrets_full.into_active_and_secret_tree(suite, 1, config.ratchet_limits)?;
        let mut private_keys = PrivateTreeKeys::new();
        private_keys.set(0, leaf_sk);

        Ok(Self {
            suite,
            own_leaf: 0,
            revision: 0,
            suspended: false,
            evicted: false,
            config,
            group_context: Arc::new(group_context),
            group_context_bytes: Arc::from(gc_bytes),
            interim_transcript_hash,
            tree: Arc::new(tree),
            epoch_secrets,
            secret_tree,
            sig_seed: SecretArray::new(*sig_seed),
            cached_sig_key: Arc::new(OnceLock::new()),
            private_keys,
            queue: ProposalQueue::new(),
            past_epochs: Vec::new(),
            suspended_reinit: None,
            unknown_optional_tlvs: Vec::new(),
            _provider: PhantomData,
        })
    }

    /// Join an existing group from an `MLSMessage(Welcome)` or raw `Welcome` bytes without
    /// wall-clock leaf lifetime validation (`now_secs = None`, suitable for historical catch-up).
    /// Use [`Self::join_from_welcome_at`] to pass an explicit `Some(now_secs)` timestamp, or
    /// [`Self::join_from_welcome_with_revision`] when also restoring a monotonic revision floor.
    pub fn join_from_welcome(
        welcome_bytes: &[u8],
        kp: &KeyPackage,
        kp_secrets: &KeyPackageSecrets,
        external_tree: Option<RatchetTree>,
        config: GroupConfig,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<Self> {
        Self::join_from_welcome_at(welcome_bytes, kp, kp_secrets, external_tree, None, config, psk_lookup)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn join_from_welcome_inner(
        welcome_bytes: &[u8],
        kp: &KeyPackage,
        kp_secrets: &KeyPackageSecrets,
        external_tree: Option<RatchetTree>,
        now_secs: Option<u64>,
        initial_revision: u64,
        config: GroupConfig,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<(Self, Vec<PreSharedKeyId>)> {
        config.validate()?;
        let welcome = match MlsMessage::from_bytes(welcome_bytes) {
            Ok(MlsMessage {
                body: MlsMessageBody::Welcome(w),
                ..
            }) => *w,
            _ => Welcome::from_bytes(welcome_bytes)?,
        };
        let joined =
            process_welcome::<P>(&welcome, kp, kp_secrets, external_tree, now_secs, psk_lookup)?;
        for l in 0..joined.tree.n_leaves() {
            if let Some(leaf) = joined.tree.leaf(l) {
                check_leaf_lifetime_span(leaf, config.max_leaf_lifetime)?;
            }
        }
        let suite = joined.group_context.cipher_suite;
        let n_leaves = joined.tree.n_leaves();
        let (epoch_secrets, secret_tree) = joined
            .epoch_secrets
            .into_active_and_secret_tree(suite, n_leaves, config.ratchet_limits)?;
        let gc_bytes: Arc<[u8]> = Arc::from(joined.group_context.to_bytes()?);
        let g = Self {
            suite,
            own_leaf: joined.own_leaf,
            revision: initial_revision,
            suspended: false,
            evicted: false,
            config,
            group_context: Arc::new(joined.group_context),
            group_context_bytes: gc_bytes,
            interim_transcript_hash: joined.interim_transcript_hash,
            tree: Arc::new(joined.tree),
            epoch_secrets,
            secret_tree,
            sig_seed: kp_secrets.sig_seed.clone(),
            cached_sig_key: Arc::new(OnceLock::new()),
            private_keys: joined.private_keys,
            queue: ProposalQueue::new(),
            past_epochs: Vec::new(),
            suspended_reinit: None,
            unknown_optional_tlvs: Vec::new(),
            _provider: PhantomData,
        };
        Ok((g, joined.psks))
    }

    /// Join from `Welcome` with explicit `now_secs` leaf lifetime validation.
    pub fn join_from_welcome_at(
        welcome_bytes: &[u8],
        kp: &KeyPackage,
        kp_secrets: &KeyPackageSecrets,
        external_tree: Option<RatchetTree>,
        now_secs: Option<u64>,
        config: GroupConfig,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<Self> {
        Self::join_from_welcome_with_revision(
            welcome_bytes,
            kp,
            kp_secrets,
            external_tree,
            now_secs,
            0,
            config,
            psk_lookup,
        )
    }

    /// Join from `Welcome` with explicit `now_secs` and monotonic `initial_revision` floor
    /// (pass `prior_revision + 1` when rejoining a group after eviction so snapshot rollback
    /// protection remains monotonic across rejoins).
    #[allow(clippy::too_many_arguments)]
    pub fn join_from_welcome_with_revision(
        welcome_bytes: &[u8],
        kp: &KeyPackage,
        kp_secrets: &KeyPackageSecrets,
        external_tree: Option<RatchetTree>,
        now_secs: Option<u64>,
        initial_revision: u64,
        config: GroupConfig,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<Self> {
        let (group, psks) = Self::join_from_welcome_inner(
            welcome_bytes,
            kp,
            kp_secrets,
            external_tree,
            now_secs,
            initial_revision,
            config,
            psk_lookup,
        )?;
        // RFC 9420 §11.2–11.3: ReInit & Branch Welcomes MUST use `join_reinit_from_welcome`
        // or `join_branch_from_welcome` so predecessor parameter & membership checks run (F-26).
        if psks.iter().any(|p| {
            matches!(
                p.psk,
                crate::types::Psk::Resumption {
                    usage: crate::types::ResumptionPskUsage::Reinit
                        | crate::types::ResumptionPskUsage::Branch,
                    ..
                }
            )
        }) {
            return Err(Error::ReInitError);
        }
        Ok(group)
    }

    // --- Accessors ---

    pub fn suite(&self) -> CipherSuite { self.suite }
    pub fn group_id(&self) -> &[u8] { &self.group_context.group_id }
    pub fn epoch(&self) -> u64 { self.group_context.epoch }
    pub fn revision(&self) -> u64 { self.revision }
    pub fn own_leaf(&self) -> u32 { self.own_leaf }
    pub fn is_suspended(&self) -> bool { self.suspended }
    pub fn is_evicted(&self) -> bool { self.evicted }
    pub fn config(&self) -> GroupConfig { self.config }
    /// Update whether unauthenticated `Sender::NewMemberProposal` (`Add`) proposals are accepted.
    /// Advances `revision` with checked overflow when changed.
    pub fn set_allow_new_member_proposals(&mut self, allow: bool) -> Result<()> {
        if self.config.allow_new_member_proposals != allow {
            let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
            self.config.allow_new_member_proposals = allow;
            self.revision = next_rev;
        }
        Ok(())
    }
    /// Update local maximum `KeyPackage` leaf lifetime span (seconds, F-30). Not serialized in
    /// Snapshot v2; call after `restore*` to re-apply a custom policy. Advances `revision` on change.
    pub fn set_max_leaf_lifetime(&mut self, max_leaf_lifetime: Option<u64>) -> Result<()> {
        if self.config.max_leaf_lifetime != max_leaf_lifetime {
            let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
            self.config.max_leaf_lifetime = max_leaf_lifetime;
            self.revision = next_rev;
        }
        Ok(())
    }
    pub fn suspended_reinit(&self) -> Option<&ReInitProposal> { self.suspended_reinit.as_ref() }
    pub fn group_context(&self) -> &GroupContext { &self.group_context }
    pub fn tree(&self) -> &RatchetTree { &self.tree }
    /// Iterate over non-blank `(leaf_index, &LeafNode)` entries (for terminal `is_evicted()` groups,
    /// reflects the last-known prior-epoch public tree rather than current live membership).
    pub fn members(&self) -> impl Iterator<Item = (u32, &LeafNode)> {
        (0..self.tree.n_leaves()).filter_map(|l| self.tree.leaf(l).map(|node| (l, node)))
    }
    /// Look up a specific member's `LeafNode` by leaf index.
    pub fn member(&self, leaf_idx: u32) -> Option<&LeafNode> { self.tree.leaf(leaf_idx) }
    /// Non-blank member count (last-known prior-epoch count when `is_evicted()` is true).
    pub fn member_count(&self) -> usize { self.members().count() }
    /// Return leaf indices of active members whose `KeyPackage` leaf lifetime is expired at `now_secs`
    /// (lets hosts inspect/prune idle expired leaves without blocking catch-up Welcome joins, F-29).
    pub fn expired_peer_leaves(&self, now_secs: u64) -> Vec<u32> {
        self.members()
            .filter_map(|(idx, leaf)| match leaf.leaf_node_source {
                LeafNodeSource::KeyPackage(lt) if !lt.is_valid_at(now_secs) => Some(idx),
                _ => None,
            })
            .collect()
    }
    /// Encode the `RatchetTree` in RFC 9420 §12.4.3.3 wire format (last-known prior-epoch public
    /// tree when `is_evicted()` is true; out-of-band distribution only while active).
    pub fn export_ratchet_tree(&self) -> Result<Vec<u8>> { self.tree.encode_wire() }
    pub fn tree_hash(&self) -> &[u8] { &self.group_context.tree_hash }
    pub fn epoch_authenticator(&self) -> Result<&[u8]> {
        if self.evicted { return Err(Error::GroupEvicted); }
        Ok(self.epoch_secrets.epoch_authenticator.as_slice())
    }
    pub fn resumption_psk(&self) -> Result<SecretBytes> {
        if self.evicted { return Err(Error::GroupEvicted); }
        Ok(self.epoch_secrets.resumption_psk.clone())
    }
    pub fn pending_proposals(&self) -> &[PendingProposal] { &self.queue.pending }
    pub fn export_secret(&self, label: &[u8], context: &[u8], length: usize) -> Result<SecretBytes> {
        if self.evicted { return Err(Error::GroupEvicted); }
        self.epoch_secrets.export_secret::<P>(self.suite, label, context, length)
    }

    /// Export signed `MLSMessage(GroupInfo)` for external commits or inspection.
    pub fn export_group_info(
        &self,
        include_tree: bool,
        include_external_pub: bool,
        rng: &mut impl CryptoRng,
    ) -> Result<Vec<u8>> {
        self.check_active()?;
        let confirmation_tag = compute_confirmation_tag::<P>(
            self.suite,
            self.epoch_secrets.confirmation_key.as_slice(),
            &self.group_context.confirmed_transcript_hash,
        )?;
        let gi = make_group_info_cached::<P>(
            self.suite,
            &self.group_context,
            &self.tree,
            self.epoch_secrets.external_secret.as_slice(),
            confirmation_tag,
            self.own_leaf,
            include_tree,
            include_external_pub,
            self.expanded_sig_key(),
            self.sig_seed.as_array(),
            rng,
        )?;
        MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::GroupInfo(Box::new(gi)),
        }
        .to_bytes()
    }

    pub(crate) fn check_active(&self) -> Result<()> {
        if self.evicted {
            return Err(Error::GroupEvicted);
        }
        if self.suspended {
            return Err(Error::GroupSuspended);
        }
        Ok(())
    }

    pub(crate) fn collect_leaf_changes(old_tree: &RatchetTree, new_tree: &RatchetTree) -> Vec<LeafChange> {
        let max_leaves = old_tree.n_leaves().max(new_tree.n_leaves());
        let mut out = Vec::new();
        for l in 0..max_leaves {
            let old = old_tree.leaf(l);
            let new = new_tree.leaf(l);
            if let (Some(a), Some(b)) = (old, new)
                && core::ptr::eq(a, b)
            {
                continue;
            }
            if old != new {
                out.push(LeafChange {
                    leaf_index: l,
                    old_leaf: old.cloned(),
                    new_leaf: new.cloned(),
                });
            }
        }
        out
    }

    pub(crate) fn build_next_past_epochs(&self) -> Vec<PastEpochState> {
        if self.config.max_past_epochs == 0 {
            return Vec::new();
        }
        // Only clone the newest `max_past_epochs - 1` retained entries so an expired oldest
        // PastEpochState (and its SecretTree) is never cloned just to be dropped (#25).
        let keep_prior = self.config.max_past_epochs - 1;
        let start = self.past_epochs.len().saturating_sub(keep_prior);
        let mut out = Vec::with_capacity(self.past_epochs.len() - start + 1);
        out.extend_from_slice(&self.past_epochs[start..]);
        let members: Vec<PastEpochMember> = self
            .members()
            .map(|(leaf_index, leaf)| PastEpochMember {
                leaf_index,
                signature_key: leaf.signature_key.clone(),
                credential: leaf.credential.clone(),
            })
            .collect();
        out.push(PastEpochState {
            epoch: self.group_context.epoch,
            n_leaves: self.tree.n_leaves(),
            group_context: self.group_context.clone(),
            group_context_bytes: self.group_context_bytes.clone(),
            members: Arc::from(members),
            sender_data_secret: self.epoch_secrets.sender_data_secret.clone(),
            secret_tree: self.secret_tree.clone(),
            resumption_psk: self.epoch_secrets.resumption_psk.clone(),
        });
        out
    }

    /// Expire retained past epochs strictly older than `older_than_epoch`.
    pub fn expire_past_epochs(&mut self, older_than_epoch: u64) -> Result<()> {
        let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
        self.past_epochs.retain(|pe| pe.epoch >= older_than_epoch);
        self.revision = next_rev;
        Ok(())
    }

    /// Serialize into single canonical MAC-authenticated Snapshot v2 `SecretBytes` (empty external AAD).
    ///
    /// # Security
    /// `storage_mac_key` provides **authenticity and anti-rollback integrity ONLY — NOT encryption at rest**.
    /// Encrypt the returned `SecretBytes` with at-rest AEAD before writing to untrusted storage.
    pub fn snapshot(&self, storage_mac_key: &[u8; 32]) -> Result<SecretBytes> {
        self.snapshot_with_aad(storage_mac_key, &[])
    }

    /// Single-pass zero-reallocation Snapshot v2 serialization with external `aad` MAC binding.
    /// Does NOT clone the ratchet tree, secret tree, or past epochs.
    ///
    /// # Security
    /// `storage_mac_key` + `aad` provides **authenticity and anti-rollback integrity ONLY — NOT
    /// encryption at rest**. The returned `SecretBytes` contain plaintext secret keys; hosts MUST
    /// encrypt snapshots with at-rest AEAD before persisting to untrusted storage.
    pub fn snapshot_with_aad(&self, storage_mac_key: &[u8; 32], aad: &[u8]) -> Result<SecretBytes> {
        let view = SnapshotView {
            suite: self.suite,
            own_leaf: self.own_leaf,
            revision: self.revision,
            suspended: self.suspended,
            evicted: self.evicted,
            allow_new_member_proposals: self.config.allow_new_member_proposals,
            limits: self.config.ratchet_limits,
            max_past_epochs: self.config.max_past_epochs,
            group_context: &self.group_context,
            interim_transcript_hash: &self.interim_transcript_hash,
            tree: &self.tree,
            epoch_secrets: &self.epoch_secrets,
            secret_tree: &self.secret_tree,
            sig_seed: &self.sig_seed,
            private_keys: &self.private_keys,
            queue: &self.queue,
            past_epochs: &self.past_epochs,
            suspended_reinit: self.suspended_reinit.as_ref(),
            unknown_optional_tlvs: &self.unknown_optional_tlvs,
        };
        encode_snapshot_view_with_aad::<P>(&view, storage_mac_key, aad)
    }

    pub(crate) fn expanded_sig_key(&self) -> Option<&ExpandedSigKey> {
        if P::USES_STANDARD_SIG {
            Some(
                self.cached_sig_key
                    .get_or_init(|| ExpandedSigKey::from_seed(self.suite, self.sig_seed.as_array())),
            )
        } else {
            None
        }
    }

    pub(crate) fn from_snapshot_data(d: Box<SnapshotData>, padding_size: usize) -> Self {
        let d = *d;
        let gc_bytes: Arc<[u8]> = Arc::from(d.group_context.to_bytes().unwrap_or_default());
        Self {
            suite: d.suite,
            own_leaf: d.own_leaf,
            revision: d.revision,
            suspended: d.suspended,
            evicted: d.evicted,
            config: GroupConfig {
                ratchet_limits: d.limits,
                max_past_epochs: d.max_past_epochs,
                padding_size,
                allow_new_member_proposals: d.allow_new_member_proposals,
                max_leaf_lifetime: None,
            },
            group_context: Arc::new(d.group_context),
            group_context_bytes: gc_bytes,
            interim_transcript_hash: d.interim_transcript_hash,
            tree: Arc::new(d.tree),
            epoch_secrets: d.epoch_secrets,
            secret_tree: d.secret_tree,
            sig_seed: d.sig_seed,
            cached_sig_key: Arc::new(OnceLock::new()),
            private_keys: d.private_keys,
            queue: d.queue,
            past_epochs: d.past_epochs,
            suspended_reinit: d.suspended_reinit,
            unknown_optional_tlvs: d.unknown_optional_tlvs,
            _provider: PhantomData,
        }
    }

    /// Restore from a locally persisted Snapshot v2 authenticated by `storage_mac_key`
    /// (the MAC key is the integrity trust boundary). Fast path for mobile/NSE wakes.
    pub fn restore(
        bytes: &[u8],
        storage_mac_key: &[u8; 32],
        expected_group_id: Option<&[u8]>,
        min_revision: u64,
        padding_size: usize,
    ) -> Result<Self> {
        Self::restore_with_aad(bytes, storage_mac_key, &[], expected_group_id, min_revision, padding_size)
    }

    /// Like `restore`, additionally binding caller-supplied external `aad` into the Snapshot MAC.
    pub fn restore_with_aad(
        bytes: &[u8],
        storage_mac_key: &[u8; 32],
        aad: &[u8],
        expected_group_id: Option<&[u8]>,
        min_revision: u64,
        padding_size: usize,
    ) -> Result<Self> {
        let d = decode_snapshot_boxed_with_aad::<P>(
            bytes,
            storage_mac_key,
            aad,
            expected_group_id,
            min_revision,
        )?;
        Ok(Self::from_snapshot_data(d, padding_size))
    }

    /// Restore from a Snapshot v2 authenticated by `storage_mac_key`, additionally re-verifying
    /// all `RatchetTree` leaf signatures/parent hashes, own keypairs, transcript lengths, queued
    /// proposals, and past-epoch signature keys (`O(N)`).
    pub fn restore_verified(
        bytes: &[u8],
        storage_mac_key: &[u8; 32],
        expected_group_id: Option<&[u8]>,
        min_revision: u64,
        padding_size: usize,
    ) -> Result<Self> {
        Self::restore_verified_with_aad(bytes, storage_mac_key, &[], expected_group_id, min_revision, padding_size)
    }

    /// Like `restore_verified`, additionally binding caller-supplied external `aad` into the MAC.
    pub fn restore_verified_with_aad(
        bytes: &[u8],
        storage_mac_key: &[u8; 32],
        aad: &[u8],
        expected_group_id: Option<&[u8]>,
        min_revision: u64,
        padding_size: usize,
    ) -> Result<Self> {
        let d = decode_snapshot_boxed_verified_with_aad::<P>(
            bytes,
            storage_mac_key,
            aad,
            expected_group_id,
            min_revision,
        )?;
        Ok(Self::from_snapshot_data(d, padding_size))
    }

    /// Inspect unknown optional snapshot TLVs preserved across same-epoch snapshot/restore
    /// (cleared automatically on epoch transition in `merge_staged_commit` because unknown optional
    /// TLVs are epoch-scoped).
    pub fn unknown_optional_tlvs(&self) -> &[(u16, Vec<u8>)] {
        &self.unknown_optional_tlvs
    }
}

pub(crate) fn check_leaf_lifetime_span(
    leaf: &LeafNode,
    max_leaf_lifetime: Option<u64>,
) -> Result<()> {
    if let Some(max_lt) = max_leaf_lifetime
        && let LeafNodeSource::KeyPackage(lt) = leaf.leaf_node_source
        && lt.not_after.saturating_sub(lt.not_before) > max_lt
    {
        return Err(Error::ExpiredLifetime);
    }
    Ok(())
}
