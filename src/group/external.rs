//! RFC 9420 §12.4.3.2 & draft-ietf-mls-extensions-11 §§4.7–4.8, §6.3.1 External Commit joins.

use core::marker::PhantomData;
use std::sync::{Arc, OnceLock};
use rand_core::CryptoRng;

use crate::codec::{Decode, Encode, Reader};
use crate::commit::{
    apply_commit_proposals, finalize_epoch_transition, validate_tree_capabilities,
};
use crate::crypto::{CryptoProvider, ct_eq, sign_with_label, verify_with_label};
use crate::extensions::{
    AppComponentProcessor, ExtensionSite, check_leaf_capabilities, check_leaf_supports_context,
    find_extension, validate_extensions, validate_message_aad,
};
use crate::framing::{
    AuthenticatedContent, FramedContent, FramedContentAuthData, FramedContentBody, MlsMessage,
    MlsMessageBody, PublicMessage,
};
use crate::hpke;
use crate::key_schedule::{compute_interim_transcript_hash, compute_psk_secret};
use crate::proposals::{
    Commit, PendingProposal, Proposal, ProposalOrRef, ProposalQueue, make_proposal_ref,
};
use crate::tree::{PrivateTreeKeys, RatchetTree};
use crate::types::{
    Capabilities, Credential, Error, Extension, GroupInfo, LeafNode, LeafNodeSource,
    PreSharedKeyId, ProtocolVersion, Result, SecretArray, SecretBytes, Sender, WireFormat,
};

use super::{Group, GroupConfig};

/// Identity-equivalence matcher for ExternalCommit self-removal & Branch/ReInit membership checks.
pub type CredentialMatcher<'a> = dyn Fn(&Credential, &Credential) -> bool + 'a;

/// Optional parameters for `Group::join_by_external_commit_with_options`.
#[derive(Default)]
pub struct ExternalCommitOptions<'a> {
    /// Wire-encoded `MLSMessage(PublicMessage)` containing `Proposal::SelfRemove` from existing
    /// members to be validated and referenced in the External Commit (draft-11 §6.3.1).
    pub pending_self_removes: &'a [Vec<u8>],
    /// Optional identity-equivalence predicate for matching an inline `Remove` target's credential
    /// against the joiner's credential (defaults to exact `Credential` equality).
    pub identity_matcher: Option<&'a CredentialMatcher<'a>>,
    /// Optional draft-11 §§4.7–4.8 `AppComponentProcessor` for `AppDataUpdate` proposals.
    pub app_processor: Option<&'a AppComponentProcessor<'a>>,
    /// Initial monotonic state revision for the resynced/joined group (set to
    /// `previous_group.revision() + 1` on self-resync to preserve snapshot anti-rollback floors!).
    pub initial_revision: u64,
    /// Optional wall-clock timestamp (seconds) for validating `KeyPackage`-sourced leaf lifetimes
    /// in the imported `RatchetTree` during External Commit join (`None` skips clock check, F-29).
    pub now_secs: Option<u64>,
}

impl<P: CryptoProvider> Group<P> {
    /// Join a group via RFC 9420 §12.4.3.2 External Commit (`NewMemberCommit`).
    /// Returns `(new_group, commit_mls_message_bytes)`.
    #[allow(clippy::too_many_arguments)]
    pub fn join_by_external_commit(
        group_info_bytes: &[u8],
        external_tree: Option<RatchetTree>,
        credential: Credential,
        sig_seed: &[u8; 32],
        capabilities: Capabilities,
        leaf_extensions: Vec<Extension>,
        extra_proposals: Vec<Proposal>,
        authenticated_data: Vec<u8>,
        config: GroupConfig,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
        rng: &mut impl CryptoRng,
    ) -> Result<(Self, Vec<u8>)> {
        Self::join_by_external_commit_with_options(
            group_info_bytes,
            external_tree,
            credential,
            sig_seed,
            capabilities,
            leaf_extensions,
            extra_proposals,
            authenticated_data,
            config,
            ExternalCommitOptions::default(),
            psk_lookup,
            rng,
        )
    }

    /// Join a group via RFC 9420 §12.4.3.2 External Commit with draft-11 pending `SelfRemove`
    /// references, optional `AppComponentProcessor`, custom identity matcher, and monotonic
    /// `initial_revision` preservation across resync.
    #[allow(clippy::too_many_arguments)]
    pub fn join_by_external_commit_with_options(
        group_info_bytes: &[u8],
        external_tree: Option<RatchetTree>,
        credential: Credential,
        sig_seed: &[u8; 32],
        capabilities: Capabilities,
        leaf_extensions: Vec<Extension>,
        extra_proposals: Vec<Proposal>,
        authenticated_data: Vec<u8>,
        config: GroupConfig,
        opts: ExternalCommitOptions<'_>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
        rng: &mut impl CryptoRng,
    ) -> Result<(Self, Vec<u8>)> {
        config.validate()?;
        let gi = match MlsMessage::from_bytes(group_info_bytes) {
            Ok(MlsMessage {
                body: MlsMessageBody::GroupInfo(g),
                ..
            }) => *g,
            _ => GroupInfo::from_bytes(group_info_bytes)?,
        };
        if gi.group_context.group_id.is_empty() {
            return Err(Error::GroupIdMismatch);
        }
        let suite = gi.group_context.cipher_suite;
        validate_extensions(&gi.extensions, ExtensionSite::GroupInfo)?;
        validate_extensions(&gi.group_context.extensions, ExtensionSite::GroupContext)?;
        validate_extensions(&leaf_extensions, ExtensionSite::LeafNode)?;
        validate_message_aad(&gi.group_context.extensions, &authenticated_data)?;

        let mut tree = match find_extension(&gi.extensions, Extension::RATCHET_TREE) {
            Some(raw) => RatchetTree::decode_wire(raw)?,
            None => external_tree.ok_or(Error::ExternalCommitError)?,
        };
        if !ct_eq(
            &tree.compute_and_cache_tree_hash::<P>(suite)?,
            &gi.group_context.tree_hash,
        ) {
            return Err(Error::InvalidTreeHash);
        }
        tree.validate::<P>(suite, &gi.group_context.group_id)?;
        for l in 0..tree.n_leaves() {
            if let Some(leaf) = tree.leaf(l) {
                super::check_leaf_lifetime_span(leaf, config.max_leaf_lifetime)?;
                if let Some(now) = opts.now_secs
                    && let LeafNodeSource::KeyPackage(lt) = leaf.leaf_node_source
                    && !lt.is_valid_at(now)
                {
                    return Err(Error::ExpiredLifetime);
                }
            }
        }
        let signer_leaf = tree.leaf(gi.signer).ok_or(Error::ExternalCommitError)?;
        verify_with_label::<P>(
            suite,
            &signer_leaf.signature_key,
            b"GroupInfoTBS",
            &gi.encode_tbs()?,
            &gi.signature,
        )?;

        // RFC 9420 §12.4.3.2: any inline Remove in ExternalCommit MUST target joiner's own identity
        let mut removed_old_enc_key: Option<Vec<u8>> = None;
        for p in &extra_proposals {
            if let Proposal::Remove(target) = p {
                let target_leaf = tree.leaf(*target).ok_or(Error::ExternalCommitError)?;
                let matched = match opts.identity_matcher {
                    Some(m) => m(&target_leaf.credential, &credential),
                    None => target_leaf.credential == credential,
                };
                if !matched {
                    return Err(Error::ExternalCommitError);
                }
                removed_old_enc_key = Some(target_leaf.encryption_key.clone());
            }
        }

        // Draft-11 §6.3.1: validate external SelfRemove PublicMessages against GroupInfo's tree
        let mut temp_queue = ProposalQueue::new();
        let mut sr_refs: Vec<ProposalOrRef> = Vec::with_capacity(opts.pending_self_removes.len());
        for raw_sr in opts.pending_self_removes {
            let msg = MlsMessage::from_bytes(raw_sr)?;
            let MlsMessageBody::PublicMessage(pm) = msg.body else {
                return Err(Error::ExternalCommitError);
            };
            if pm.content.group_id != gi.group_context.group_id
                || pm.content.epoch != gi.group_context.epoch
            {
                return Err(Error::ExternalCommitError);
            }
            let Sender::Member(sr_leaf) = pm.content.sender else {
                return Err(Error::ExternalCommitError);
            };
            if !matches!(
                pm.content.body,
                FramedContentBody::Proposal(ref p) if matches!(**p, Proposal::SelfRemove)
            ) {
                return Err(Error::ExternalCommitError);
            }
            // Enforce negotiated SafeAAD on supplied external SelfRemove PublicMessages!
            validate_message_aad(
                &gi.group_context.extensions,
                &pm.content.authenticated_data,
            )?;
            let sr_node = tree.leaf(sr_leaf).ok_or(Error::ExternalCommitError)?;
            let tbs = pm
                .content
                .encode_tbs(WireFormat::PublicMessage, Some(&gi.group_context))?;
            verify_with_label::<P>(
                suite,
                &sr_node.signature_key,
                b"FramedContentTBS",
                &tbs,
                &pm.auth.signature,
            )?;
            let auth = AuthenticatedContent {
                wire_format: WireFormat::PublicMessage,
                content: pm.content,
                auth: pm.auth,
            };
            let pref = make_proposal_ref::<P>(suite, &auth.to_bytes()?)?;
            temp_queue.add(PendingProposal {
                reference: pref.clone(),
                sender: Sender::Member(sr_leaf),
                proposal: Proposal::SelfRemove,
            })?;
            sr_refs.push(ProposalOrRef::Reference(pref));
        }

        let ext_pub_raw = find_extension(&gi.extensions, Extension::EXTERNAL_PUB)
            .ok_or(Error::ExternalCommitError)?;
        let mut r = Reader::new(ext_pub_raw);
        let ext_pub = r.read_opaque()?;
        r.finish()?;

        let (kem_output, init_secret) = hpke::external_init_sender::<P>(suite, &ext_pub, rng)?;

        let mut proposals = Vec::with_capacity(1 + sr_refs.len() + extra_proposals.len());
        proposals.push(ProposalOrRef::Proposal(Box::new(Proposal::ExternalInit(
            kem_output,
        ))));
        proposals.extend(sr_refs);
        for p in extra_proposals {
            proposals.push(ProposalOrRef::Proposal(Box::new(p)));
        }

        let applied = apply_commit_proposals::<P>(
            suite,
            &gi.group_context,
            &tree,
            &temp_queue,
            Sender::NewMemberCommit,
            None,
            &proposals,
            None,
            opts.app_processor,
        )?;
        let mut new_tree = applied.new_tree;
        let sig_pk = P::sig_public_key(suite, sig_seed);
        let placeholder_leaf = LeafNode {
            encryption_key: Vec::new(),
            signature_key: sig_pk,
            credential,
            capabilities,
            leaf_node_source: LeafNodeSource::Commit(Vec::new()),
            extensions: leaf_extensions,
            signature: Vec::new(),
        };
        check_leaf_capabilities(suite, &placeholder_leaf)?;
        check_leaf_supports_context(&applied.new_extensions, &placeholder_leaf)?;
        for &pt in &applied.non_default_prop_types {
            if !placeholder_leaf.capabilities.proposals.contains(&pt) {
                return Err(Error::UnsupportedProposalType(pt));
            }
        }
        let own_leaf = new_tree.add_leaf(placeholder_leaf.clone())?;
        new_tree.truncate_right_halves()?;

        let mut next_gc_template = gi.group_context.clone();
        next_gc_template.epoch = gi
            .group_context
            .epoch
            .checked_add(1)
            .ok_or(Error::RevisionOverflow)?;
        next_gc_template.extensions = applied.new_extensions.clone();

        let mut leaf_secret = SecretBytes::zeroed(suite.hash_len());
        rng.fill_bytes(leaf_secret.as_mut_slice());
        let encap = new_tree.encap_path::<P>(
            suite,
            own_leaf,
            placeholder_leaf,
            leaf_secret.as_slice(),
            &next_gc_template,
            &[own_leaf],
            sig_seed,
            rng,
        )?;
        if let Some(ref old_ek) = removed_old_enc_key
            && ct_eq(old_ek, &encap.update_path.leaf_node.encryption_key)
        {
            return Err(Error::DuplicateKeyInTree);
        }
        new_tree.check_unique_keys()?;
        validate_tree_capabilities::<P>(suite, &applied.new_extensions, &new_tree)?;

        let commit = Commit {
            proposals,
            path: Some(encap.update_path),
        };
        let framed = FramedContent {
            group_id: gi.group_context.group_id.clone(),
            epoch: gi.group_context.epoch,
            sender: Sender::NewMemberCommit,
            authenticated_data: authenticated_data.clone(),
            body: FramedContentBody::Commit(Box::new(commit.clone())),
        };
        let tbs = framed.encode_tbs(WireFormat::PublicMessage, Some(&gi.group_context))?;
        let signature = sign_with_label::<P>(suite, sig_seed, b"FramedContentTBS", &tbs, rng)?;

        let mut psk_pairs = Vec::with_capacity(applied.psks.len());
        for pid in &applied.psks {
            let val = psk_lookup(pid).ok_or(Error::MissingPsk)?;
            psk_pairs.push((pid.clone(), val));
        }
        let psk_secret = compute_psk_secret::<P>(suite, &psk_pairs)?;
        let prev_interim = compute_interim_transcript_hash::<P>(
            suite,
            &gi.group_context.confirmed_transcript_hash,
            &gi.confirmation_tag,
        )?;
        let (new_gc, epoch_secrets_full, confirmation_tag, interim_transcript_hash) =
            finalize_epoch_transition::<P>(
                suite,
                &gi.group_context,
                &prev_interim,
                &new_tree,
                applied.new_extensions,
                init_secret.as_slice(),
                encap.commit_secret.as_slice(),
                psk_secret.as_slice(),
                WireFormat::PublicMessage,
                &Sender::NewMemberCommit,
                &authenticated_data,
                &commit,
                &signature,
            )?;

        let pub_msg = PublicMessage {
            content: framed,
            auth: FramedContentAuthData {
                signature,
                confirmation_tag: Some(confirmation_tag),
            },
            membership_tag: None,
        };
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(Box::new(pub_msg)),
        }
        .to_bytes()?;

        let mut private_keys = PrivateTreeKeys::new();
        for (node, sk) in encap.new_path_keys {
            private_keys.set_boxed(node, sk);
        }
        let (epoch_secrets, secret_tree) = epoch_secrets_full.into_active_and_secret_tree(
            suite,
            new_tree.n_leaves(),
            config.ratchet_limits,
        )?;

        let gc_bytes: Arc<[u8]> = Arc::from(new_gc.to_bytes()?);
        let group = Self {
            suite,
            own_leaf,
            revision: opts.initial_revision,
            suspended: false,
            evicted: false,
            config,
            group_context: Arc::new(new_gc),
            group_context_bytes: gc_bytes,
            interim_transcript_hash,
            tree: Arc::new(new_tree),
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
        };
        Ok((group, wire))
    }
}
