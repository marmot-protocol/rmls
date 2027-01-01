//! Outbound application messages, proposals (`propose_update`, `propose_self_remove`),
//! Commit creation, and validated `merge_staged_commit`.

use core::marker::PhantomData;
use std::sync::{Arc, OnceLock};
use rand_core::CryptoRng;

use crate::codec::Encode;
use crate::commit::{
    finalize_epoch_transition, make_group_info_cached, make_welcome, validate_incoming_proposal,
    validate_tree_capabilities,
};
use crate::crypto::{CryptoProvider, ct_eq, sign_with_label_cached};
use crate::extensions::{
    AppComponentProcessor, ExtensionSite, check_leaf_capabilities, check_leaf_supports_context,
    validate_extensions, validate_message_aad_fast,
};
use crate::framing::{
    AuthenticatedContent, FramedContent, FramedContentBody, MlsMessage, MlsMessageBody,
    protect_private_message_peek, protect_public_message, sign_framed_content_cached,
};
use crate::hpke;
use crate::key_schedule::compute_psk_secret;
use crate::proposals::{Commit, PendingProposal, Proposal, ProposalQueue, make_proposal_ref};
use crate::types::{
    Capabilities, Credential, Error, Extension, LeafNode, LeafNodeSource, PreSharedKeyId,
    ProtocolVersion, Result, SecretArray, SecretBytes, Sender, WireFormat,
};

use super::select::select_and_apply_commit_proposals;
use super::{Group, StagedCommit};

/// Optional parameters for `Group::create_commit_with_options`.
#[derive(Default)]
pub struct CommitOptions<'a> {
    /// Optional draft-11 §§4.7–4.8 `AppComponentProcessor` callback for `AppDataUpdate`.
    pub app_processor: Option<&'a AppComponentProcessor<'a>>,
    /// When `true`, omit the inline RFC 9420 §12.4.3.3 `ratchet_tree` extension from the emitted
    /// `Welcome`'s `GroupInfo` (and `StagedCommit::group_info`) so the host can distribute the
    /// ratchet tree out-of-band (e.g. via [`StagedCommit::export_ratchet_tree`] or
    /// [`Group::export_ratchet_tree`]). Defaults to `false` (embeds inline `ratchet_tree`).
    pub omit_welcome_ratchet_tree: bool,
    /// When `true`, include an `UpdatePath` even when the committed proposals do not strictly
    /// require one (e.g., Add-only commits for PCS / Welcome `path_secret` delivery,
    /// RFC 9420 §12.4.1). `rmls` omits `UpdatePath` on `ReInit` commits (where it is optional
    /// per RFC 9420 §12.4), so `force_path` has no effect on `ReInit` commits. Defaults to `false`.
    pub force_path: bool,
}

impl<P: CryptoProvider> StagedCommit<P> {
    /// Encode the post-commit `RatchetTree` in RFC 9420 §12.4.3.3 wire format BEFORE calling
    /// `merge_staged_commit` (for out-of-band ratchet-tree delivery alongside a tree-less
    /// `Welcome`). Returns `Ok(None)` when `self.self_removed()` is true.
    pub fn export_ratchet_tree(&self) -> Result<Option<Vec<u8>>> {
        match &self.next_group {
            Some(g) => Ok(Some(g.export_ratchet_tree()?)),
            None => Ok(None),
        }
    }
}

impl<P: CryptoProvider> Group<P> {
    /// Encrypt an application message as `MLSMessage(PrivateMessage)`.
    /// Validate-first: checks not suspended, no pending proposals, SafeAAD, and revision overflow
    /// BEFORE consuming any send ratchet generation!
    pub fn create_application_message(
        &mut self,
        plaintext: &[u8],
        authenticated_data: Vec<u8>,
        rng: &mut impl CryptoRng,
    ) -> Result<Vec<u8>> {
        self.check_active()?;
        if !self.queue.is_empty() {
            return Err(Error::PendingProposalsBlockApplication);
        }
        if plaintext.len() > crate::codec::DEFAULT_MAX_OPAQUE
            || authenticated_data.len() > crate::codec::DEFAULT_MAX_OPAQUE
        {
            return Err(Error::LimitExceeded);
        }
        validate_message_aad_fast(&self.group_context.extensions, &authenticated_data)?;
        let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;

        let content = FramedContent {
            group_id: self.group_context.group_id.clone(),
            epoch: self.group_context.epoch,
            sender: Sender::Member(self.own_leaf),
            authenticated_data,
            body: FramedContentBody::Application(plaintext.to_vec()),
        };
        let mut auth = sign_framed_content_cached::<P>(
            self.suite,
            WireFormat::PrivateMessage,
            content,
            Some(&self.group_context_bytes),
            None,
            self.expanded_sig_key(),
            self.sig_seed.as_array(),
            rng,
        )?;

        let protect_res = protect_private_message_peek::<P>(
            self.suite,
            &auth,
            &self.secret_tree,
            self.epoch_secrets.sender_data_secret.as_slice(),
            self.own_leaf,
            self.config.padding_size,
            rng,
        );
        // Zeroize outbound plaintext copy before returning on both success & error paths (F-16).
        if let FramedContentBody::Application(ref mut app) = auth.content.body {
            zeroize::Zeroize::zeroize(app);
        }
        let (priv_msg, send_plan) = protect_res?;
        if priv_msg.ciphertext.len() > crate::codec::DEFAULT_MAX_OPAQUE {
            return Err(Error::LimitExceeded);
        }
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PrivateMessage(Box::new(priv_msg)),
        }
        .to_bytes()?;
        if wire.len() > crate::codec::DEFAULT_MAX_OPAQUE {
            return Err(Error::LimitExceeded);
        }

        self.secret_tree.commit_send_key::<P>(send_plan)?;
        self.revision = next_rev;
        Ok(wire)
    }

    fn send_proposal_inner(
        &mut self,
        proposal: Proposal,
        authenticated_data: Vec<u8>,
        as_private: bool,
        update_sk: Option<SecretArray<32>>,
        rng: &mut impl CryptoRng,
    ) -> Result<(Vec<u8>, Vec<u8>)> {
        self.check_active()?;
        proposal.validate_syntax()?;
        if authenticated_data.len() > crate::codec::DEFAULT_MAX_OPAQUE {
            return Err(Error::LimitExceeded);
        }
        validate_message_aad_fast(&self.group_context.extensions, &authenticated_data)?;
        let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;

        let is_self_remove = matches!(proposal, Proposal::SelfRemove);
        if is_self_remove {
            if as_private {
                return Err(Error::InvalidProposal);
            }
            if self.queue.own_self_remove.is_some() {
                return Err(Error::DuplicateSelfRemoveInEpoch);
            }
        }

        let wf = if as_private {
            WireFormat::PrivateMessage
        } else {
            WireFormat::PublicMessage
        };
        // Apply the exact same semantic & capability validation to outbound proposals as inbound!
        validate_incoming_proposal::<P>(
            self.suite,
            &self.group_context,
            &self.tree,
            Sender::Member(self.own_leaf),
            wf,
            &proposal,
            None,
            self.config.allow_new_member_proposals,
        )?;
        if let Proposal::Add(ref kp) = proposal {
            super::check_leaf_lifetime_span(&kp.leaf_node, self.config.max_leaf_lifetime)?;
        }
        let content = FramedContent {
            group_id: self.group_context.group_id.clone(),
            epoch: self.group_context.epoch,
            sender: Sender::Member(self.own_leaf),
            authenticated_data,
            body: FramedContentBody::Proposal(Box::new(proposal.clone())),
        };
        let auth = sign_framed_content_cached::<P>(
            self.suite,
            wf,
            content,
            Some(&self.group_context_bytes),
            None,
            self.expanded_sig_key(),
            self.sig_seed.as_array(),
            rng,
        )?;
        let prop_ref = make_proposal_ref::<P>(self.suite, &auth.to_bytes()?)?;

        let (wire, send_plan) = if as_private {
            let (pm, plan) = protect_private_message_peek::<P>(
                self.suite,
                &auth,
                &self.secret_tree,
                self.epoch_secrets.sender_data_secret.as_slice(),
                self.own_leaf,
                self.config.padding_size,
                rng,
            )?;
            let w = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::PrivateMessage(Box::new(pm)),
            }
            .to_bytes()?;
            (w, Some(plan))
        } else {
            let pm = protect_public_message::<P>(
                self.suite,
                auth,
                &self.group_context,
                Some(self.epoch_secrets.membership_key.as_slice()),
            )?;
            let w = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::PublicMessage(Box::new(pm)),
            }
            .to_bytes()?;
            (w, None)
        };

        // Reject oversized wire proposals upfront BEFORE queueing or committing a send key so
        // peers and local snapshot restore can always decode the emitted proposal.
        if wire.len() > crate::codec::DEFAULT_MAX_OPAQUE {
            return Err(Error::LimitExceeded);
        }
        let item = PendingProposal {
            reference: prop_ref.clone(),
            sender: Sender::Member(self.own_leaf),
            proposal: if is_self_remove {
                Proposal::SelfRemove
            } else {
                proposal
            },
        };
        self.queue.check_can_add(&item)?;
        if update_sk.is_some() {
            self.queue.check_can_record_update_key(&prop_ref)?;
        }

        if let Some(plan) = send_plan {
            self.secret_tree.commit_send_key::<P>(plan)?;
        }
        self.queue.push_checked(item);
        if is_self_remove {
            self.queue.own_self_remove = Some((prop_ref.clone(), self.own_leaf));
        } else if let Some(sk) = update_sk {
            self.queue.record_own_update_key_checked(prop_ref.clone(), sk);
        }
        self.revision = next_rev;
        Ok((wire, prop_ref))
    }

    /// Create and queue a member proposal (public or private).
    /// Raw `Proposal::Update` and `Proposal::ExternalInit` are rejected — use `propose_update`
    /// so the freshly generated leaf private key is retained safely for commit merge!
    pub fn send_proposal(
        &mut self,
        proposal: Proposal,
        authenticated_data: Vec<u8>,
        as_private: bool,
        rng: &mut impl CryptoRng,
    ) -> Result<(Vec<u8>, Vec<u8>)> {
        if matches!(proposal, Proposal::Update(_) | Proposal::ExternalInit(_)) {
            return Err(Error::InvalidProposal);
        }
        self.send_proposal_inner(proposal, authenticated_data, as_private, None, rng)
    }

    /// Create, sign, and queue an `Update` proposal with a fresh leaf HPKE keypair, retaining the
    /// corresponding private key so this member can decrypt the epoch when a peer commits it.
    #[allow(clippy::too_many_arguments)]
    pub fn propose_update(
        &mut self,
        new_credential: Option<Credential>,
        new_capabilities: Option<Capabilities>,
        new_leaf_extensions: Option<Vec<Extension>>,
        authenticated_data: Vec<u8>,
        as_private: bool,
        rng: &mut impl CryptoRng,
    ) -> Result<(Vec<u8>, Vec<u8>)> {
        self.check_active()?;
        if self.queue.pending_update_keys.len() >= crate::proposals::MAX_PENDING_PER_SENDER {
            return Err(Error::LimitExceeded);
        }
        let cur = self
            .tree
            .leaf(self.own_leaf)
            .ok_or(Error::InvalidLeafNode)?;

        let mut leaf_ikm = SecretArray::<32>::zeroed();
        rng.fill_bytes(leaf_ikm.as_mut_array());
        let (leaf_sk, leaf_pk) = hpke::derive_key_pair::<P>(self.suite, leaf_ikm.as_slice())?;
        if ct_eq(&leaf_pk, &cur.encryption_key) {
            return Err(Error::DuplicateKeyInTree);
        }

        let extensions = new_leaf_extensions.unwrap_or_else(|| cur.extensions.clone());
        validate_extensions(&extensions, ExtensionSite::LeafNode)?;
        let mut leaf = LeafNode {
            encryption_key: leaf_pk,
            signature_key: P::sig_public_key(self.suite, self.sig_seed.as_array()),
            credential: new_credential.unwrap_or_else(|| cur.credential.clone()),
            capabilities: new_capabilities.unwrap_or_else(|| cur.capabilities.clone()),
            leaf_node_source: LeafNodeSource::Update,
            extensions,
            signature: Vec::new(),
        };
        check_leaf_capabilities(self.suite, &leaf)?;
        check_leaf_supports_context(&self.group_context.extensions, &leaf)?;
        let tbs = leaf.encode_tbs(Some(&self.group_context.group_id), Some(self.own_leaf))?;
        leaf.signature = sign_with_label_cached::<P>(
            self.suite,
            self.expanded_sig_key(),
            self.sig_seed.as_array(),
            b"LeafNodeTBS",
            &tbs,
            rng,
        )?;

        self.send_proposal_inner(
            Proposal::Update(Box::new(leaf)),
            authenticated_data,
            as_private,
            Some(leaf_sk),
            rng,
        )
    }

    /// Issue a public `SelfRemove` proposal (epoch-bound: at most once per epoch across all 4 suites).
    pub fn propose_self_remove(
        &mut self,
        authenticated_data: Vec<u8>,
        rng: &mut impl CryptoRng,
    ) -> Result<(Vec<u8>, Vec<u8>)> {
        self.send_proposal(Proposal::SelfRemove, authenticated_data, false, rng)
    }

    /// Drop a single pending proposal by reference (preserves epoch-bound `SelfRemove` retention!).
    pub fn drop_proposal(&mut self, reference: &[u8]) -> Result<bool> {
        self.check_active()?;
        let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
        let dropped = self.queue.drop_by_ref(reference);
        if dropped {
            self.revision = next_rev;
        }
        Ok(dropped)
    }

    /// Clear all pending proposals (checks active & revision overflow FIRST; preserves `SelfRemove`!).
    pub fn clear_pending(&mut self) -> Result<()> {
        self.check_active()?;
        let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
        self.queue.clear_pending();
        self.revision = next_rev;
        Ok(())
    }

    /// Stage a public or private Commit (validate-first, mutate-last: constructs Welcome BEFORE
    /// advancing any ratchet or local state!).
    #[allow(clippy::too_many_arguments)]
    pub fn create_commit(
        &mut self,
        inline_proposals: Vec<Proposal>,
        include_pending: bool,
        authenticated_data: Vec<u8>,
        as_private: bool,
        now_secs: Option<u64>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
        rng: &mut impl CryptoRng,
    ) -> Result<StagedCommit<P>> {
        self.create_commit_with_processor(
            inline_proposals,
            include_pending,
            authenticated_data,
            as_private,
            now_secs,
            None,
            psk_lookup,
            rng,
        )
    }

    /// Stage a public or private Commit with an optional draft-11 §§4.7–4.8 `AppComponentProcessor`.
    #[allow(clippy::too_many_arguments)]
    pub fn create_commit_with_processor(
        &mut self,
        inline_proposals: Vec<Proposal>,
        include_pending: bool,
        authenticated_data: Vec<u8>,
        as_private: bool,
        now_secs: Option<u64>,
        processor: Option<&AppComponentProcessor<'_>>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
        rng: &mut impl CryptoRng,
    ) -> Result<StagedCommit<P>> {
        self.create_commit_with_options(
            inline_proposals,
            include_pending,
            authenticated_data,
            as_private,
            now_secs,
            CommitOptions {
                app_processor: processor,
                omit_welcome_ratchet_tree: false,
                force_path: false,
            },
            psk_lookup,
            rng,
        )
    }

    /// Stage a public or private Commit with explicit [`CommitOptions`] (supporting optional
    /// draft-11 `AppComponentProcessor` and opting out of inline `ratchet_tree` in `Welcome`).
    #[allow(clippy::too_many_arguments)]
    pub fn create_commit_with_options(
        &mut self,
        inline_proposals: Vec<Proposal>,
        include_pending: bool,
        authenticated_data: Vec<u8>,
        as_private: bool,
        now_secs: Option<u64>,
        opts: CommitOptions<'_>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
        rng: &mut impl CryptoRng,
    ) -> Result<StagedCommit<P>> {
        let processor = opts.app_processor;
        self.check_active()?;
        validate_message_aad_fast(&self.group_context.extensions, &authenticated_data)?;
        let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
        // Private commits bump revision on send AND again on merge; fail upfront if +2 overflows
        let merged_rev = if as_private {
            self.revision.checked_add(2).ok_or(Error::RevisionOverflow)?
        } else {
            next_rev
        };

        let (refs_and_props, applied, skipped_proposal_refs) =
            select_and_apply_commit_proposals::<P>(
                self.suite,
                self.own_leaf,
                &self.group_context,
                &self.tree,
                &self.queue,
                inline_proposals,
                include_pending,
                self.config.allow_new_member_proposals,
                self.config.max_leaf_lifetime,
                now_secs,
                processor,
                psk_lookup,
            )?;

        let mut new_tree = applied.new_tree;
        let mut new_private_keys = self.private_keys.clone();
        new_private_keys.retain_nodes(&new_tree);

        let include_path = (applied.path_required || opts.force_path) && applied.reinit.is_none();
        let (update_path, commit_secret, path_secrets) = if include_path {
            let cur_leaf = new_tree
                .leaf(self.own_leaf)
                .ok_or(Error::InvalidLeafNode)?
                .clone();
            let mut next_gc_template = (*self.group_context).clone();
            next_gc_template.epoch = self
                .group_context
                .epoch
                .checked_add(1)
                .ok_or(Error::RevisionOverflow)?;
            next_gc_template.extensions = applied.new_extensions.clone();

            let mut leaf_secret = SecretBytes::zeroed(self.suite.hash_len());
            rng.fill_bytes(leaf_secret.as_mut_slice());
            let encap = new_tree.encap_path_cached::<P>(
                self.suite,
                self.own_leaf,
                cur_leaf,
                leaf_secret.as_slice(),
                &next_gc_template,
                &applied.added_leaf_indices,
                self.expanded_sig_key(),
                self.sig_seed.as_array(),
                rng,
            )?;
            new_tree.check_unique_keys()?;
            validate_tree_capabilities::<P>(self.suite, &applied.new_extensions, &new_tree)?;
            for (node, sk) in encap.new_path_keys {
                new_private_keys.set_boxed(node, sk);
            }
            (Some(encap.update_path), encap.commit_secret, encap.path_secrets)
        } else {
            let _ = new_tree.compute_and_cache_tree_hash::<P>(self.suite)?;
            (None, SecretBytes::zeroed(self.suite.hash_len()), Vec::new())
        };

        let commit = Commit {
            proposals: refs_and_props,
            path: update_path,
        };
        let wf = if as_private {
            WireFormat::PrivateMessage
        } else {
            WireFormat::PublicMessage
        };
        let content = FramedContent {
            group_id: self.group_context.group_id.clone(),
            epoch: self.group_context.epoch,
            sender: Sender::Member(self.own_leaf),
            authenticated_data: authenticated_data.clone(),
            body: FramedContentBody::Commit(Box::new(commit.clone())),
        };
        let tbs = content.encode_tbs_with_gc_bytes(wf, Some(&self.group_context_bytes))?;
        let signature = sign_with_label_cached::<P>(
            self.suite,
            self.expanded_sig_key(),
            self.sig_seed.as_array(),
            b"FramedContentTBS",
            &tbs,
            rng,
        )?;

        let mut psk_pairs = Vec::with_capacity(applied.psks.len());
        for pid in &applied.psks {
            let val = psk_lookup(pid).ok_or(Error::MissingPsk)?;
            psk_pairs.push((pid.clone(), val));
        }
        let psk_secret = compute_psk_secret::<P>(self.suite, &psk_pairs)?;

        let (new_gc, new_epoch_secrets_full, confirmation_tag, new_interim) =
            finalize_epoch_transition::<P>(
                self.suite,
                &self.group_context,
                &self.interim_transcript_hash,
                &new_tree,
                applied.new_extensions.clone(),
                self.epoch_secrets.init_secret.as_slice(),
                commit_secret.as_slice(),
                psk_secret.as_slice(),
                wf,
                &Sender::Member(self.own_leaf),
                &authenticated_data,
                &commit,
                &signature,
            )?;

        // Lazy GroupInfo: construct & sign GroupInfo ONLY when this Commit adds new members!
        // (Callers needing a signed GroupInfo without Adds can call `group.export_group_info`.)
        let (welcome_bytes, gi_bytes) = if !applied.added_members.is_empty() {
            let gi = make_group_info_cached::<P>(
                self.suite,
                &new_gc,
                &new_tree,
                new_epoch_secrets_full.external_secret.as_slice(),
                confirmation_tag.clone(),
                self.own_leaf,
                !opts.omit_welcome_ratchet_tree,
                true,
                self.expanded_sig_key(),
                self.sig_seed.as_array(),
                rng,
            )?;
            let w = make_welcome::<P>(
                self.suite,
                &gi,
                &new_epoch_secrets_full,
                &applied.added_members,
                self.own_leaf,
                &path_secrets,
                &applied.psks,
                rng,
            )?;
            let wb = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::Welcome(Box::new(w)),
            }
            .to_bytes()?;
            // Reject oversized Welcomes upfront so the committer never merges an epoch joiners
            // cannot decode under MAX_TREE_WIRE_BYTES (64 MiB, supports 4,096-leaf PQ trees).
            if wb.len() > crate::tree::MAX_TREE_WIRE_BYTES {
                return Err(Error::LimitExceeded);
            }
            let gib = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::GroupInfo(Box::new(gi)),
            }
            .to_bytes()?;
            (Some(wb), Some(gib))
        } else {
            (None, None)
        };

        let auth = AuthenticatedContent {
            wire_format: wf,
            content,
            auth: crate::framing::FramedContentAuthData {
                signature,
                confirmation_tag: Some(confirmation_tag),
            },
        };

        let (commit_wire, send_plan) = if as_private {
            let (pm, plan) = protect_private_message_peek::<P>(
                self.suite,
                &auth,
                &self.secret_tree,
                self.epoch_secrets.sender_data_secret.as_slice(),
                self.own_leaf,
                self.config.padding_size,
                rng,
            )?;
            let w = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::PrivateMessage(Box::new(pm)),
            }
            .to_bytes()?;
            (w, Some(plan))
        } else {
            let pm = protect_public_message::<P>(
                self.suite,
                auth,
                &self.group_context,
                Some(self.epoch_secrets.membership_key.as_slice()),
            )?;
            let w = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::PublicMessage(Box::new(pm)),
            }
            .to_bytes()?;
            (w, None)
        };

        // Reject oversized Commit wire messages upfront so the committer never merges an epoch
        // peers cannot decode under DEFAULT_MAX_OPAQUE (16 MiB).
        if commit_wire.len() > crate::codec::DEFAULT_MAX_OPAQUE {
            return Err(Error::LimitExceeded);
        }

        // RFC 9420 §9.2: delete joiner_secret, welcome_secret, epoch_secret & move encryption_secret!
        let (next_active_secrets, next_secret_tree) = new_epoch_secrets_full
            .into_active_and_secret_tree(
                self.suite,
                new_tree.n_leaves(),
                self.config.ratchet_limits,
            )?;

        let committer_credential = new_tree.leaf(self.own_leaf).map(|l| l.credential.clone());
        let committer_signature_key = new_tree
            .leaf(self.own_leaf)
            .map(|l| l.signature_key.clone());
        let leaf_changes = Self::collect_leaf_changes(&self.tree, &new_tree);
        let new_gc_bytes: Arc<[u8]> = Arc::from(new_gc.to_bytes()?);
        // Construct `next_group` directly without cloning `self.secret_tree`/`self.past_epochs`/`self.queue`!
        let next_group = Group {
            suite: self.suite,
            own_leaf: self.own_leaf,
            revision: merged_rev,
            suspended: applied.reinit.is_some(),
            evicted: false,
            config: self.config,
            group_context: Arc::new(new_gc),
            group_context_bytes: new_gc_bytes,
            interim_transcript_hash: new_interim,
            tree: Arc::new(new_tree),
            epoch_secrets: next_active_secrets,
            secret_tree: next_secret_tree,
            sig_seed: self.sig_seed.clone(),
            cached_sig_key: self.cached_sig_key.clone(),
            private_keys: new_private_keys,
            queue: ProposalQueue::new(),
            past_epochs: Vec::new(),
            suspended_reinit: applied.reinit.clone(),
            unknown_optional_tlvs: Vec::new(),
            _provider: PhantomData,
        };

        // Only after EVERYTHING succeeded do we commit the outbound private send generation on `self`
        if let Some(plan) = send_plan {
            self.secret_tree.commit_send_key::<P>(plan)?;
            self.revision = next_rev;
        }

        Ok(StagedCommit {
            sender: Sender::Member(self.own_leaf),
            is_external: false,
            authenticated_data,
            committer_credential,
            committer_signature_key,
            commit_message: Some(commit_wire),
            welcome: welcome_bytes,
            group_info: gi_bytes,
            added_leaves: applied.added_leaf_indices,
            removed_leaves: applied.removed_leaves,
            updated_leaves: applied.updated_leaves,
            leaf_changes,
            skipped_proposal_refs,
            new_extensions: applied.new_extensions,
            psks: applied.psks,
            ephemerals: applied.ephemerals,
            reinit: applied.reinit,
            base_own_leaf: self.own_leaf,
            base_group_id: self.group_context.group_id.clone(),
            base_epoch: self.group_context.epoch,
            base_tree_hash: self.group_context.tree_hash.clone(),
            base_interim_transcript_hash: self.interim_transcript_hash.clone(),
            next_group: Some(Box::new(next_group)),
        })
    }

    /// Convenience alias for `create_commit(..., as_private = true, ...)`.
    #[allow(clippy::too_many_arguments)]
    pub fn create_private_commit(
        &mut self,
        inline_proposals: Vec<Proposal>,
        include_pending: bool,
        authenticated_data: Vec<u8>,
        now_secs: Option<u64>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
        rng: &mut impl CryptoRng,
    ) -> Result<StagedCommit<P>> {
        self.create_commit(
            inline_proposals,
            include_pending,
            authenticated_data,
            true,
            now_secs,
            psk_lookup,
            rng,
        )
    }

    /// Atomically install a previously staged Commit candidate onto `self`.
    /// - Rejects stale commits (mismatched own_leaf, group ID, epoch, tree hash, or interim transcript hash).
    /// - When `staged.self_removed()` is true, cleanly transitions `self` into the terminal
    ///   `is_evicted()` state, clearing pending proposals/keys/past epochs and advancing revision.
    /// - Otherwise rebuilds `past_epochs` from live `self` so intervening delayed-message decrypts
    ///   and `expire_past_epochs` are NEVER reverted or replayed!
    pub fn merge_staged_commit(&mut self, staged: StagedCommit<P>) -> Result<()> {
        self.check_active()?;
        if staged.base_own_leaf != self.own_leaf
            || staged.base_group_id != self.group_context.group_id
            || staged.base_epoch != self.group_context.epoch
            || !ct_eq(&staged.base_tree_hash, &self.group_context.tree_hash)
            || !ct_eq(
                &staged.base_interim_transcript_hash,
                &self.interim_transcript_hash,
            )
        {
            return Err(Error::StaleStagedCommit);
        }
        let min_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
        let Some(mut next) = staged.next_group else {
            let nh = self.suite.hash_len();
            // Validate-first, mutate-last: construct zeroed SecretTree BEFORE mutating live fields!
            let zero_st = crate::secret_tree::SecretTree::new(
                self.suite,
                SecretBytes::zeroed(nh),
                self.tree.n_leaves(),
                self.config.ratchet_limits,
            )?;
            self.evicted = true;
            self.revision = min_rev;
            self.queue.reset_for_new_epoch();
            self.private_keys = crate::tree::PrivateTreeKeys::new();
            self.past_epochs.clear();
            self.sig_seed = crate::types::SecretArray::zeroed();
            self.cached_sig_key = Arc::new(OnceLock::new());
            self.secret_tree = zero_st;
            self.epoch_secrets = crate::key_schedule::ActiveEpochSecrets {
                sender_data_secret: SecretBytes::zeroed(nh),
                exporter_secret: SecretBytes::zeroed(nh),
                epoch_authenticator: SecretBytes::zeroed(nh),
                external_secret: SecretBytes::zeroed(nh),
                confirmation_key: SecretBytes::zeroed(nh),
                membership_key: SecretBytes::zeroed(nh),
                resumption_psk: SecretBytes::zeroed(nh),
                init_secret: SecretBytes::zeroed(nh),
            };
            self.unknown_optional_tlvs.clear();
            return Ok(());
        };
        // Cross-field & next-epoch safety invariant checks before mutating `*self` (F-15)
        let next_epoch = self
            .group_context
            .epoch
            .checked_add(1)
            .ok_or(Error::RevisionOverflow)?;
        if next.suite != self.suite
            || next.group_context.epoch != next_epoch
            || next.group_context.group_id != self.group_context.group_id
            || next.own_leaf != self.own_leaf
            || next.evicted
            || !next.past_epochs.is_empty()
            || next.suspended != staged.reinit.is_some()
        {
            return Err(Error::StaleStagedCommit);
        }
        // Preserve live host GroupConfig so intervening policy changes (e.g. toggling
        // `allow_new_member_proposals`) are NEVER clobbered by a previously staged commit!
        next.config = self.config;
        next.revision = next.revision.max(min_rev);
        next.past_epochs = self.build_next_past_epochs();
        *self = *next;
        Ok(())
    }
}
