//! Incoming `MLSMessage` validation, decrypt-peek/commit, proposal queuing, and Commit staging.

use core::marker::PhantomData;
use std::sync::Arc;

use crate::codec::{Decode, Encode};
use crate::commit::{
    apply_commit_proposals, finalize_epoch_transition, parse_external_senders,
    validate_incoming_proposal, validate_tree_capabilities,
};
use crate::crypto::{CryptoProvider, ct_eq};
use crate::extensions::{
    AppComponentProcessor, ExtensionSite, check_leaf_capabilities, check_leaf_supports_context,
    validate_extensions, validate_message_aad_fast,
};
use crate::framing::{
    AuthenticatedContent, FramedContentBody, MlsMessage, MlsMessageBody, PrivateMessage,
    PublicMessage, unprotect_private_message_peek_fast, unprotect_public_message,
};
use crate::hpke;
use crate::key_schedule::{compute_psk_secret, verify_confirmation_tag};
use crate::proposals::{
    Commit, PendingProposal, Proposal, ProposalOrRef, ProposalQueue, make_proposal_ref,
};
use crate::tree_math;
use crate::types::{ContentType, Error, PreSharedKeyId, Result, SecretBytes, Sender};

use super::{CredentialMatcher, Group, ProcessedMessage, StagedCommit};

/// Result of [`Group::process_message_detailed`], pairing `ProcessedMessage` with the decrypted
/// `PrivateMessage` sender-ratchet `generation` (for draft-11 §6.1 `AppAck` message ranges;
/// `None` for `PublicMessage` frames).
pub struct ReceivedMessage<P: CryptoProvider> {
    pub message: ProcessedMessage<P>,
    pub generation: Option<u32>,
}

/// Optional receiver-side hooks for `Group::process_message_with_options`.
#[derive(Default)]
pub struct ProcessMessageOptions<'a> {
    /// Optional draft-11 §§4.7–4.8 `AppComponentProcessor` callback for `AppDataUpdate`.
    pub app_processor: Option<&'a AppComponentProcessor<'a>>,
    /// Optional identity-equivalence predicate matching `ExternalCommitOptions::identity_matcher`
    /// when validating an External Commit's inline `Remove` target against the joiner's credential.
    pub identity_matcher: Option<&'a CredentialMatcher<'a>>,
}

impl<P: CryptoProvider> Group<P> {
    /// Process an incoming wire `MLSMessage` (`PublicMessage` or `PrivateMessage`).
    /// Strictly validate-first, mutate-last:
    /// - `NonzeroPadding` rejected BEFORE signature verify & ratchet advance (zero burn).
    /// - Failed proposals/commits leave `&mut self` completely untouched.
    pub fn process_message(
        &mut self,
        wire_bytes: &[u8],
        now_secs: Option<u64>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<ProcessedMessage<P>> {
        self.process_message_with_options(
            wire_bytes,
            now_secs,
            ProcessMessageOptions::default(),
            psk_lookup,
        )
    }

    /// Process an incoming wire `MLSMessage` with an optional draft-11 §§4.7–4.8
    /// `AppComponentProcessor` callback for ordered `AppDataUpdate` semantics.
    pub fn process_message_with_processor(
        &mut self,
        wire_bytes: &[u8],
        now_secs: Option<u64>,
        processor: Option<&AppComponentProcessor<'_>>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<ProcessedMessage<P>> {
        self.process_message_with_options(
            wire_bytes,
            now_secs,
            ProcessMessageOptions {
                app_processor: processor,
                identity_matcher: None,
            },
            psk_lookup,
        )
    }

    /// Process an incoming wire `MLSMessage` with optional `AppComponentProcessor` and
    /// `ExternalCommit` resync `identity_matcher` (symmetric with `ExternalCommitOptions`).
    pub fn process_message_with_options(
        &mut self,
        wire_bytes: &[u8],
        now_secs: Option<u64>,
        opts: ProcessMessageOptions<'_>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<ProcessedMessage<P>> {
        self.process_message_detailed(wire_bytes, now_secs, opts, psk_lookup)
            .map(|r| r.message)
    }

    /// Process an incoming wire `MLSMessage` and also return the decrypted `PrivateMessage`
    /// sender-ratchet `generation` (`Some(gen)` for `PrivateMessage`, `None` for `PublicMessage`),
    /// enabling draft-11 §6.1 `AppAck` `MessageRange` tracking without changing `ProcessedMessage`.
    pub fn process_message_detailed(
        &mut self,
        wire_bytes: &[u8],
        now_secs: Option<u64>,
        opts: ProcessMessageOptions<'_>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<ReceivedMessage<P>> {
        if wire_bytes.len() > crate::tree::MAX_TREE_WIRE_BYTES {
            return Err(Error::LimitExceeded);
        }
        let msg = MlsMessage::from_bytes(wire_bytes)?;
        match msg.body {
            MlsMessageBody::PublicMessage(pm) => Ok(ReceivedMessage {
                message: self.process_public_message(*pm, now_secs, opts, psk_lookup)?,
                generation: None,
            }),
            MlsMessageBody::PrivateMessage(pm) => {
                self.process_private_message(*pm, now_secs, opts, psk_lookup)
            }
            _ => Err(Error::InvalidProposal),
        }
    }

    fn process_public_message(
        &mut self,
        pm: PublicMessage,
        now_secs: Option<u64>,
        opts: ProcessMessageOptions<'_>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<ProcessedMessage<P>> {
        self.check_active()?;
        if pm.content.group_id != self.group_context.group_id {
            return Err(Error::GroupIdMismatch);
        }
        if pm.content.epoch != self.group_context.epoch {
            return Err(Error::InvalidEpoch);
        }
        validate_message_aad_fast(
            &self.group_context.extensions,
            &pm.content.authenticated_data,
        )?;

        let sender_pk = match pm.content.sender {
            Sender::Member(l) => self
                .tree
                .leaf(l)
                .ok_or(Error::InvalidSender)?
                .signature_key
                .clone(),
            Sender::External(idx) => {
                let ext_senders = parse_external_senders(&self.group_context.extensions)?;
                ext_senders
                    .get(idx as usize)
                    .ok_or(Error::InvalidSender)?
                    .signature_key
                    .clone()
            }
            Sender::NewMemberProposal => {
                if !self.config.allow_new_member_proposals {
                    return Err(Error::PolicyRejected);
                }
                if let FramedContentBody::Proposal(ref p) = pm.content.body {
                    if let Proposal::Add(ref kp) = **p {
                        kp.leaf_node.signature_key.clone()
                    } else {
                        return Err(Error::InvalidSender);
                    }
                } else {
                    return Err(Error::InvalidSender);
                }
            }
            Sender::NewMemberCommit => {
                if let FramedContentBody::Commit(ref c) = pm.content.body {
                    c.path
                        .as_ref()
                        .ok_or(Error::MissingUpdatePath)?
                        .leaf_node
                        .signature_key
                        .clone()
                } else {
                    return Err(Error::InvalidSender);
                }
            }
        };

        let auth = unprotect_public_message::<P>(
            self.suite,
            &pm,
            &self.group_context,
            self.epoch_secrets.membership_key.as_slice(),
            &sender_pk,
        )?;
        self.process_authenticated_content(auth, now_secs, opts, psk_lookup)
    }

    fn process_private_message(
        &mut self,
        pm: PrivateMessage,
        now_secs: Option<u64>,
        opts: ProcessMessageOptions<'_>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<ReceivedMessage<P>> {
        if self.evicted {
            return Err(Error::GroupEvicted);
        }
        if pm.group_id != self.group_context.group_id {
            return Err(Error::GroupIdMismatch);
        }

        // Delayed application message from a retained past epoch
        if pm.epoch < self.group_context.epoch {
            if pm.content_type != ContentType::Application {
                return Err(Error::InvalidEpoch);
            }
            let pe_idx = self
                .past_epochs
                .iter()
                .position(|pe| pe.epoch == pm.epoch)
                .ok_or(Error::InvalidEpoch)?;
            let pe = &self.past_epochs[pe_idx];
            validate_message_aad_fast(&pe.group_context.extensions, &pm.authenticated_data)?;
            let unprot = unprotect_private_message_peek_fast::<P>(
                self.suite,
                &pm,
                &pe.group_context.group_id,
                pe.epoch,
                Some(&pe.group_context_bytes),
                Some(&pe.group_context),
                |l| pe.member_sig_key(l),
                &pe.secret_tree,
                pe.sender_data_secret.as_slice(),
                Some(self.own_leaf),
            )?;
            let FramedContentBody::Application(mut plaintext) = unprot.auth_content.content.body else {
                return Err(Error::InvalidProposal);
            };
            let next_rev = match self.revision.checked_add(1) {
                Some(r) => r,
                None => {
                    zeroize::Zeroize::zeroize(&mut plaintext);
                    return Err(Error::RevisionOverflow);
                }
            };
            if let Err(e) = self.past_epochs[pe_idx]
                .secret_tree
                .commit_receive_key::<P>(unprot.ratchet_plan)
            {
                zeroize::Zeroize::zeroize(&mut plaintext);
                return Err(e);
            }
            self.revision = next_rev;
            return Ok(ReceivedMessage {
                message: ProcessedMessage::Application {
                    sender_leaf: unprot.sender_data.leaf_index,
                    epoch: pm.epoch,
                    authenticated_data: unprot.auth_content.content.authenticated_data,
                    plaintext,
                },
                generation: Some(unprot.sender_data.generation),
            });
        }

        self.check_active()?;
        if pm.epoch != self.group_context.epoch {
            return Err(Error::InvalidEpoch);
        }
        // Validate negotiated SafeAAD BEFORE AEAD decryption (F-32).
        validate_message_aad_fast(&self.group_context.extensions, &pm.authenticated_data)?;

        // Validate-first: peek & decrypt & check NonzeroPadding & verify signature BEFORE ratchet commit!
        let unprot = unprotect_private_message_peek_fast::<P>(
            self.suite,
            &pm,
            &self.group_context.group_id,
            self.group_context.epoch,
            Some(&self.group_context_bytes),
            Some(&self.group_context),
            |l| self.tree.leaf(l).map(|n| n.signature_key.as_slice()),
            &self.secret_tree,
            self.epoch_secrets.sender_data_secret.as_slice(),
            Some(self.own_leaf),
        )?;

        let generation = Some(unprot.sender_data.generation);
        match unprot.auth_content.content.body {
            FramedContentBody::Application(mut plaintext) => {
                let next_rev = match self.revision.checked_add(1) {
                    Some(r) => r,
                    None => {
                        zeroize::Zeroize::zeroize(&mut plaintext);
                        return Err(Error::RevisionOverflow);
                    }
                };
                if let Err(e) = self.secret_tree.commit_receive_key::<P>(unprot.ratchet_plan) {
                    zeroize::Zeroize::zeroize(&mut plaintext);
                    return Err(e);
                }
                self.revision = next_rev;
                Ok(ReceivedMessage {
                    message: ProcessedMessage::Application {
                        sender_leaf: unprot.sender_data.leaf_index,
                        epoch: pm.epoch,
                        authenticated_data: unprot.auth_content.content.authenticated_data,
                        plaintext,
                    },
                    generation,
                })
            }
            FramedContentBody::Proposal(ref prop) => {
                // Validate-first, mutate-last WITHOUT cloning the full Group!
                validate_incoming_proposal::<P>(
                    self.suite,
                    &self.group_context,
                    &self.tree,
                    unprot.auth_content.content.sender,
                    unprot.auth_content.wire_format,
                    prop,
                    now_secs,
                    self.config.allow_new_member_proposals,
                )?;
                if let Proposal::Add(ref kp) = **prop {
                    super::check_leaf_lifetime_span(&kp.leaf_node, self.config.max_leaf_lifetime)?;
                }
                let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
                let reference =
                    make_proposal_ref::<P>(self.suite, &unprot.auth_content.to_bytes()?)?;
                let item = PendingProposal {
                    reference: reference.clone(),
                    sender: unprot.auth_content.content.sender,
                    proposal: (**prop).clone(),
                };
                self.queue.check_can_add(&item)?;
                self.secret_tree
                    .commit_receive_key::<P>(unprot.ratchet_plan)?;
                self.queue.push_checked(item);
                self.revision = next_rev;
                Ok(ReceivedMessage {
                    message: ProcessedMessage::Proposal {
                        sender: unprot.auth_content.content.sender,
                        reference,
                        proposal: (**prop).clone(),
                    },
                    generation,
                })
            }
            FramedContentBody::Commit(ref commit) => {
                // Stage against read-only `&self` BEFORE advancing the receive ratchet (ZERO Group clone!)
                let recv_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
                let merged_rev = self.revision.checked_add(2).ok_or(Error::RevisionOverflow)?;
                let mut staged = self.stage_incoming_commit(
                    &unprot.auth_content,
                    commit,
                    now_secs,
                    opts,
                    psk_lookup,
                )?;
                if let Some(ref mut ng) = staged.next_group {
                    ng.revision = ng.revision.max(merged_rev);
                }
                self.secret_tree
                    .commit_receive_key::<P>(unprot.ratchet_plan)?;
                self.revision = recv_rev;
                Ok(ReceivedMessage {
                    message: ProcessedMessage::StagedCommit(Box::new(staged)),
                    generation,
                })
            }
        }
    }

    fn process_authenticated_content(
        &mut self,
        auth: AuthenticatedContent,
        now_secs: Option<u64>,
        opts: ProcessMessageOptions<'_>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<ProcessedMessage<P>> {
        match auth.content.body {
            FramedContentBody::Application(_) => Err(Error::InvalidProposal),
            FramedContentBody::Proposal(ref prop) => {
                validate_incoming_proposal::<P>(
                    self.suite,
                    &self.group_context,
                    &self.tree,
                    auth.content.sender,
                    auth.wire_format,
                    prop,
                    now_secs,
                    self.config.allow_new_member_proposals,
                )?;
                if let Proposal::Add(ref kp) = **prop {
                    super::check_leaf_lifetime_span(&kp.leaf_node, self.config.max_leaf_lifetime)?;
                }
                let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
                let reference = make_proposal_ref::<P>(self.suite, &auth.to_bytes()?)?;
                self.queue.add(PendingProposal {
                    reference: reference.clone(),
                    sender: auth.content.sender,
                    proposal: (**prop).clone(),
                })?;
                self.revision = next_rev;
                Ok(ProcessedMessage::Proposal {
                    sender: auth.content.sender,
                    reference,
                    proposal: (**prop).clone(),
                })
            }
            FramedContentBody::Commit(ref commit) => {
                let staged =
                    self.stage_incoming_commit(&auth, commit, now_secs, opts, psk_lookup)?;
                Ok(ProcessedMessage::StagedCommit(Box::new(staged)))
            }
        }
    }

    fn stage_incoming_commit(
        &self,
        auth: &AuthenticatedContent,
        commit: &Commit,
        now_secs: Option<u64>,
        opts: ProcessMessageOptions<'_>,
        psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
    ) -> Result<StagedCommit<P>> {
        let sender = auth.content.sender;
        let is_external = matches!(sender, Sender::NewMemberCommit);

        // RFC 9420 §12.4.3.2: an External Commit's inline Remove MUST target the joiner's own credential
        // (using `opts.identity_matcher` if supplied, else exact equality) AND the joiner's new
        // encryption key MUST differ from the removed leaf's encryption key!
        if is_external {
            let up = commit.path.as_ref().ok_or(Error::MissingUpdatePath)?;
            for item in &commit.proposals {
                if let ProposalOrRef::Proposal(p) = item
                    && let Proposal::Remove(target) = p.as_ref()
                {
                    let target_leaf = self.tree.leaf(*target).ok_or(Error::ExternalCommitError)?;
                    let matched = match opts.identity_matcher {
                        Some(m) => m(&target_leaf.credential, &up.leaf_node.credential),
                        None => target_leaf.credential == up.leaf_node.credential,
                    };
                    if !matched {
                        return Err(Error::ExternalCommitError);
                    }
                    if ct_eq(&target_leaf.encryption_key, &up.leaf_node.encryption_key) {
                        return Err(Error::DuplicateKeyInTree);
                    }
                }
            }
        }

        let applied = apply_commit_proposals::<P>(
            self.suite,
            &self.group_context,
            &self.tree,
            &self.queue,
            sender,
            Some(self.own_leaf),
            &commit.proposals,
            now_secs,
            opts.app_processor,
        )?;
        for (_, kp) in &applied.added_members {
            super::check_leaf_lifetime_span(&kp.leaf_node, self.config.max_leaf_lifetime)?;
        }

        if applied.path_required && commit.path.is_none() {
            return Err(Error::MissingUpdatePath);
        }

        let self_removed = applied.removed_leaves.contains(&self.own_leaf);
        let mut new_tree = applied.new_tree;
        let mut new_private_keys = self.private_keys.clone();
        new_private_keys.retain_nodes(&new_tree);
        if let Some(sk) = applied.own_update_sk {
            new_private_keys.set(tree_math::leaf_to_node(self.own_leaf)?, sk);
        }

        let sender_leaf = match sender {
            Sender::Member(l) => l,
            Sender::NewMemberCommit => {
                let up = commit.path.as_ref().ok_or(Error::MissingUpdatePath)?;
                validate_extensions(&up.leaf_node.extensions, ExtensionSite::LeafNode)?;
                check_leaf_capabilities(self.suite, &up.leaf_node)?;
                check_leaf_supports_context(&applied.new_extensions, &up.leaf_node)?;
                for &pt in &applied.non_default_prop_types {
                    if !up.leaf_node.capabilities.proposals.contains(&pt) {
                        return Err(Error::UnsupportedProposalType(pt));
                    }
                }
                let idx = new_tree.add_leaf(up.leaf_node.clone())?;
                new_tree.truncate_right_halves()?;
                idx
            }
            _ => return Err(Error::InvalidSender),
        };

        let mut exclude_leaves = applied.added_leaf_indices.clone();
        if is_external {
            exclude_leaves.push(sender_leaf);
        }

        // Validate UpdatePath, tree capabilities, ExternalInit, and PSKs BEFORE self_removed branch!
        if let Some(ref up) = commit.path {
            validate_extensions(&up.leaf_node.extensions, ExtensionSite::LeafNode)?;
            check_leaf_capabilities(self.suite, &up.leaf_node)?;
            check_leaf_supports_context(&applied.new_extensions, &up.leaf_node)?;
            new_tree.merge_update_path::<P>(
                self.suite,
                &self.group_context.group_id,
                sender_leaf,
                up,
                &exclude_leaves,
                is_external,
            )?;
            validate_tree_capabilities::<P>(self.suite, &applied.new_extensions, &new_tree)?;
        }

        let init_secret = if let Some(ref kem_out) = applied.external_init_kem {
            let (ext_priv, _) = self.epoch_secrets.external_key_pair::<P>(self.suite)?;
            hpke::external_init_receiver::<P>(self.suite, ext_priv.as_array(), kem_out)?
        } else {
            self.epoch_secrets.init_secret.clone()
        };

        let mut psk_pairs = Vec::with_capacity(applied.psks.len());
        for pid in &applied.psks {
            let val = psk_lookup(pid).ok_or(Error::MissingPsk)?;
            psk_pairs.push((pid.clone(), val));
        }
        let psk_secret = compute_psk_secret::<P>(self.suite, &psk_pairs)?;
        let committer_credential = new_tree.leaf(sender_leaf).map(|l| l.credential.clone());
        let committer_signature_key = new_tree.leaf(sender_leaf).map(|l| l.signature_key.clone());
        let leaf_changes = Self::collect_leaf_changes(&self.tree, &new_tree);

        if self_removed {
            // Removed member cannot decrypt new path_secret or verify next epoch confirmation_tag
            return Ok(StagedCommit {
                sender,
                is_external,
                authenticated_data: auth.content.authenticated_data.clone(),
                committer_credential,
                committer_signature_key,
                commit_message: None,
                welcome: None,
                group_info: None,
                added_leaves: applied.added_leaf_indices,
                removed_leaves: applied.removed_leaves,
                updated_leaves: applied.updated_leaves,
                leaf_changes,
                skipped_proposal_refs: Vec::new(),
                new_extensions: applied.new_extensions,
                psks: applied.psks,
                ephemerals: applied.ephemerals,
                reinit: applied.reinit,
                base_own_leaf: self.own_leaf,
                base_group_id: self.group_context.group_id.clone(),
                base_epoch: self.group_context.epoch,
                base_tree_hash: self.group_context.tree_hash.clone(),
                base_interim_transcript_hash: self.interim_transcript_hash.clone(),
                next_group: None,
            });
        }

        let commit_secret = if let Some(ref up) = commit.path {
            let mut next_gc_template = (*self.group_context).clone();
            next_gc_template.epoch = self
                .group_context
                .epoch
                .checked_add(1)
                .ok_or(Error::RevisionOverflow)?;
            next_gc_template.tree_hash = new_tree.compute_and_cache_tree_hash::<P>(self.suite)?;
            next_gc_template.extensions = applied.new_extensions.clone();
            let ctx_bytes = next_gc_template.to_bytes()?;
            new_tree.decap_path::<P>(
                self.suite,
                sender_leaf,
                self.own_leaf,
                up,
                &ctx_bytes,
                &exclude_leaves,
                &mut new_private_keys,
            )?
        } else {
            let _ = new_tree.compute_and_cache_tree_hash::<P>(self.suite)?;
            SecretBytes::zeroed(self.suite.hash_len())
        };

        let (new_gc, new_epoch_secrets_full, _expected_tag, new_interim) =
            finalize_epoch_transition::<P>(
                self.suite,
                &self.group_context,
                &self.interim_transcript_hash,
                &new_tree,
                applied.new_extensions.clone(),
                init_secret.as_slice(),
                commit_secret.as_slice(),
                psk_secret.as_slice(),
                auth.wire_format,
                &sender,
                &auth.content.authenticated_data,
                commit,
                &auth.auth.signature,
            )?;

        let got_tag = auth.auth.confirmation_tag.as_ref().ok_or(Error::InvalidMac)?;
        verify_confirmation_tag::<P>(
            self.suite,
            new_epoch_secrets_full.confirmation_key.as_slice(),
            &new_gc.confirmed_transcript_hash,
            got_tag,
        )?;

        let (next_active_secrets, next_secret_tree) = new_epoch_secrets_full
            .into_active_and_secret_tree(
                self.suite,
                new_tree.n_leaves(),
                self.config.ratchet_limits,
            )?;

        let next_rev = self.revision.checked_add(1).ok_or(Error::RevisionOverflow)?;
        let new_gc_bytes: Arc<[u8]> = Arc::from(new_gc.to_bytes()?);
        // Construct `next_group` directly without cloning `self.secret_tree`/`self.past_epochs`/`self.queue`!
        let next_group = Group {
            suite: self.suite,
            own_leaf: self.own_leaf,
            revision: next_rev,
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

        Ok(StagedCommit {
            sender,
            is_external,
            authenticated_data: auth.content.authenticated_data.clone(),
            committer_credential,
            committer_signature_key,
            commit_message: None,
            welcome: None,
            group_info: None,
            added_leaves: applied.added_leaf_indices,
            removed_leaves: applied.removed_leaves,
            updated_leaves: applied.updated_leaves,
            leaf_changes,
            skipped_proposal_refs: Vec::new(),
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
}
