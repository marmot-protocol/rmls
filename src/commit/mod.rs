//! RFC 9420 §12 Commit proposal resolution, validation, and epoch transition helpers.

mod welcome;
pub use welcome::{
    JoinedGroupState, KeyPackageSecrets, create_key_package, make_group_info, make_welcome,
    parse_external_senders, process_welcome, validate_key_package,
};
pub(crate) use welcome::{
    make_group_info_cached, validate_key_package_inner, verify_key_package_crypto,
};

use std::collections::{BTreeSet, HashSet};

use crate::codec::Encode;
use crate::crypto::{CryptoProvider, ct_eq, verify_with_label};
use crate::extensions::{
    AppComponentProcessor, AppDataUpdateOp, ContextRequirements, ExtensionSite,
    apply_app_data_updates_with_processor, check_leaf_capabilities, dictionary_contains_component,
    validate_extensions, validate_gce_preserves_dictionary,
};
use crate::hpke;
use crate::key_schedule::{
    EpochSecrets, compute_confirmation_tag, compute_confirmed_transcript_hash,
    compute_interim_transcript_hash,
};
use crate::proposals::{
    Commit, PROP_APP_DATA_UPDATE, PROP_APP_EPHEMERAL, PROP_SELF_REMOVE, Proposal, ProposalOrRef,
    ProposalQueue, ReInitProposal,
};
use crate::tree::RatchetTree;
use crate::types::{
    CipherSuite, ContentType, Error, Extension, GroupContext, KeyPackage, LeafNode, LeafNodeSource,
    MAX_PSKS, PreSharedKeyId, ProtocolVersion, Psk, ResumptionPskUsage, Result, SecretArray,
    Sender, WireFormat,
};

/// Validate an incoming OR outbound standalone proposal & per-sender-type allow-list BEFORE queuing (RFC 9420 §12.1).
#[allow(clippy::too_many_arguments)]
pub fn validate_incoming_proposal<P: CryptoProvider>(
    suite: CipherSuite,
    gc: &GroupContext,
    tree: &RatchetTree,
    sender: Sender,
    wire_format: WireFormat,
    proposal: &Proposal,
    now_secs: Option<u64>,
    allow_new_member_proposals: bool,
) -> Result<()> {
    proposal.validate_syntax()?;
    match sender {
        Sender::NewMemberProposal => {
            if !allow_new_member_proposals {
                return Err(Error::PolicyRejected);
            }
            let Proposal::Add(kp) = proposal else {
                return Err(Error::InvalidSender);
            };
            validate_key_package::<P>(suite, kp, &gc.extensions, now_secs)?;
        }
        Sender::External(_) => match proposal {
            Proposal::Add(kp) => validate_key_package::<P>(suite, kp, &gc.extensions, now_secs)?,
            Proposal::Remove(target) => {
                if tree.leaf(*target).is_none() {
                    return Err(Error::InvalidProposal);
                }
            }
            Proposal::PreSharedKey(pid) => validate_psk_id(suite, &gc.group_id, gc.epoch, false, pid)?,
            Proposal::GroupContextExtensions(exts) => {
                validate_gce_preserves_dictionary(&gc.extensions, exts)?;
            }
            Proposal::AppDataUpdate { component_id, op } => {
                validate_app_data_update_intake(gc, tree, *component_id, op)?;
            }
            Proposal::AppEphemeral { .. } => {
                check_all_members_support_proposal(tree, None, PROP_APP_EPHEMERAL)?;
            }
            Proposal::ReInit(r) => {
                if r.group_id == gc.group_id {
                    return Err(Error::ReInitError);
                }
            }
            Proposal::Update(_) | Proposal::SelfRemove | Proposal::ExternalInit(_) => {
                return Err(Error::InvalidSender);
            }
        },
        Sender::Member(leaf_idx) => match proposal {
            Proposal::Add(kp) => validate_key_package::<P>(suite, kp, &gc.extensions, now_secs)?,
            Proposal::Update(leaf) => {
                validate_update_leaf::<P>(suite, gc, leaf_idx, leaf)?;
                validate_update_leaf_keys_against_tree(tree, leaf_idx, leaf)?;
            }
            Proposal::Remove(target) => {
                if tree.leaf(*target).is_none() {
                    return Err(Error::InvalidProposal);
                }
            }
            Proposal::PreSharedKey(pid) => validate_psk_id(suite, &gc.group_id, gc.epoch, false, pid)?,
            Proposal::SelfRemove => {
                if wire_format != WireFormat::PublicMessage {
                    return Err(Error::InvalidProposal);
                }
                check_all_members_support_proposal(tree, Some(leaf_idx), PROP_SELF_REMOVE)?;
            }
            Proposal::GroupContextExtensions(exts) => {
                validate_gce_preserves_dictionary(&gc.extensions, exts)?;
            }
            Proposal::AppDataUpdate { component_id, op } => {
                validate_app_data_update_intake(gc, tree, *component_id, op)?;
            }
            Proposal::AppEphemeral { .. } => {
                check_all_members_support_proposal(tree, None, PROP_APP_EPHEMERAL)?;
            }
            Proposal::ExternalInit(_) => return Err(Error::InvalidProposal),
            Proposal::ReInit(r) => {
                if r.group_id == gc.group_id {
                    return Err(Error::ReInitError);
                }
            }
        },
        Sender::NewMemberCommit => return Err(Error::InvalidSender),
    }
    Ok(())
}

fn check_all_members_support_proposal(
    tree: &RatchetTree,
    exempt_leaf: Option<u32>,
    proposal_type: u16,
) -> Result<()> {
    for l in 0..tree.n_leaves() {
        if exempt_leaf == Some(l) {
            continue;
        }
        if let Some(leaf) = tree.leaf(l)
            && !leaf.capabilities.proposals.contains(&proposal_type)
        {
            return Err(Error::UnsupportedProposalType(proposal_type));
        }
    }
    Ok(())
}

fn validate_app_data_update_intake(
    gc: &GroupContext,
    tree: &RatchetTree,
    component_id: u16,
    op: &AppDataUpdateOp,
) -> Result<()> {
    check_all_members_support_proposal(tree, None, PROP_APP_DATA_UPDATE)?;
    if matches!(op, AppDataUpdateOp::Remove)
        && !dictionary_contains_component(&gc.extensions, component_id)?
    {
        return Err(Error::InvalidProposal);
    }
    Ok(())
}

fn validate_update_leaf_keys_against_tree(
    tree: &RatchetTree,
    leaf_idx: u32,
    leaf: &LeafNode,
) -> Result<()> {
    let old_leaf = tree.leaf(leaf_idx).ok_or(Error::InvalidLeafNode)?;
    if ct_eq(&old_leaf.encryption_key, &leaf.encryption_key) {
        return Err(Error::DuplicateKeyInTree);
    }
    for (idx, maybe_node) in tree.nodes().iter().enumerate() {
        if idx == (leaf_idx as usize) * 2 {
            continue;
        }
        match maybe_node.as_deref() {
            Some(crate::types::Node::Leaf(other)) => {
                if ct_eq(&other.encryption_key, &leaf.encryption_key)
                    || ct_eq(&other.signature_key, &leaf.signature_key)
                {
                    return Err(Error::DuplicateKeyInTree);
                }
            }
            Some(crate::types::Node::Parent(p))
                if ct_eq(&p.encryption_key, &leaf.encryption_key) =>
            {
                return Err(Error::DuplicateKeyInTree);
            }
            _ => {}
        }
    }
    Ok(())
}

/// Verify only the cryptographic key validity and signature of an `Update` proposal's `LeafNode`.
pub(crate) fn verify_update_leaf_crypto<P: CryptoProvider>(
    suite: CipherSuite,
    group_id: &[u8],
    leaf_idx: u32,
    leaf: &LeafNode,
) -> Result<()> {
    hpke::validate_public_key::<P>(suite, &leaf.encryption_key)?;
    P::validate_sig_key(suite, &leaf.signature_key)?;
    let tbs = leaf.encode_tbs(Some(group_id), Some(leaf_idx))?;
    verify_with_label::<P>(suite, &leaf.signature_key, b"LeafNodeTBS", &tbs, &leaf.signature)
}

/// Validate an `Update` proposal's `LeafNode`.
pub fn validate_update_leaf<P: CryptoProvider>(
    suite: CipherSuite,
    gc: &GroupContext,
    leaf_idx: u32,
    leaf: &LeafNode,
) -> Result<()> {
    let ctx_reqs = ContextRequirements::parse(&gc.extensions)?;
    validate_update_leaf_inner::<P>(suite, &gc.group_id, &ctx_reqs, leaf_idx, leaf, false)
}

fn validate_update_leaf_inner<P: CryptoProvider>(
    suite: CipherSuite,
    group_id: &[u8],
    ctx_reqs: &ContextRequirements,
    leaf_idx: u32,
    leaf: &LeafNode,
    skip_sig: bool,
) -> Result<()> {
    if !matches!(leaf.leaf_node_source, LeafNodeSource::Update) {
        return Err(Error::InvalidLeafNode);
    }
    validate_extensions(&leaf.extensions, ExtensionSite::LeafNode)?;
    check_leaf_capabilities(suite, leaf)?;
    ctx_reqs.check_leaf(leaf)?;
    if !skip_sig {
        verify_update_leaf_crypto::<P>(suite, group_id, leaf_idx, leaf)?;
    }
    Ok(())
}

/// Validate PSK nonce length & resumption usage (RFC 9420 §8.4 / §11.2 / §11.3 / §12.1.4).
pub fn validate_psk_id(
    suite: CipherSuite,
    current_group_id: &[u8],
    current_epoch: u64,
    is_external_commit: bool,
    pid: &PreSharedKeyId,
) -> Result<()> {
    if pid.psk_nonce.len() != suite.hash_len() {
        return Err(Error::InvalidProposal);
    }
    if let Psk::Resumption {
        usage,
        psk_group_id,
        ..
    } = &pid.psk
    {
        if psk_group_id.is_empty() {
            return Err(Error::InvalidProposal);
        }
        if matches!(usage, ResumptionPskUsage::Reinit | ResumptionPskUsage::Branch)
            && (current_epoch != 0
                || is_external_commit
                || psk_group_id.as_slice() == current_group_id)
        {
            return Err(Error::InvalidProposal);
        }
    }
    Ok(())
}

/// Verify mutual credential support, capabilities, and `external_senders` keys across `tree`.
pub fn validate_tree_capabilities<P: CryptoProvider>(
    suite: CipherSuite,
    gc_exts: &[Extension],
    tree: &RatchetTree,
) -> Result<()> {
    // RFC 9420 §12.1.8.1: validate every configured ExternalSender signature_key for `suite` (F-37).
    for ext_sender in parse_external_senders(gc_exts)? {
        P::validate_sig_key(suite, &ext_sender.signature_key)?;
    }
    let ctx_reqs = ContextRequirements::parse(gc_exts)?;
    let mut cred_types: Vec<u16> = Vec::new();
    for l in 0..tree.n_leaves() {
        if let Some(leaf) = tree.leaf(l) {
            check_leaf_capabilities(suite, leaf)?;
            ctx_reqs.check_leaf(leaf)?;
            let ct = leaf.credential.credential_type();
            if !cred_types.contains(&ct) {
                cred_types.push(ct);
            }
        }
    }
    for l in 0..tree.n_leaves() {
        if let Some(leaf) = tree.leaf(l) {
            for &ct in &cred_types {
                if !leaf.capabilities.credentials.contains(&ct) {
                    return Err(Error::UnsupportedCredentialType(ct));
                }
            }
        }
    }
    Ok(())
}

/// Resolved & applied Commit proposal effects before UpdatePath / key schedule.
pub struct AppliedProposals {
    pub new_tree: RatchetTree,
    pub new_extensions: Vec<Extension>,
    pub added_members: Vec<(u32, KeyPackage)>,
    pub added_leaf_indices: Vec<u32>,
    pub removed_leaves: Vec<u32>,
    pub updated_leaves: Vec<u32>,
    pub own_update_sk: Option<SecretArray<32>>,
    pub psks: Vec<PreSharedKeyId>,
    pub external_init_kem: Option<Vec<u8>>,
    pub reinit: Option<ReInitProposal>,
    pub ephemerals: Vec<(u16, Vec<u8>)>,
    pub non_default_prop_types: Vec<u16>,
    pub path_required: bool,
}

/// Resolve and apply a Commit's proposal list to a cloned tree & extensions (RFC 9420 §12.3–12.4 + draft-11).
#[allow(clippy::too_many_arguments)]
pub fn apply_commit_proposals<P: CryptoProvider>(
    suite: CipherSuite,
    current_gc: &GroupContext,
    current_tree: &RatchetTree,
    queue: &ProposalQueue,
    committer: Sender,
    own_leaf: Option<u32>,
    proposals_or_refs: &[ProposalOrRef],
    now_secs: Option<u64>,
    processor: Option<&AppComponentProcessor<'_>>,
) -> Result<AppliedProposals> {
    apply_commit_proposals_inner::<P>(
        suite,
        current_gc,
        current_tree,
        queue,
        committer,
        own_leaf,
        proposals_or_refs,
        now_secs,
        processor,
        None,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_commit_proposals_inner<P: CryptoProvider>(
    suite: CipherSuite,
    current_gc: &GroupContext,
    current_tree: &RatchetTree,
    queue: &ProposalQueue,
    committer: Sender,
    own_leaf: Option<u32>,
    proposals_or_refs: &[ProposalOrRef],
    now_secs: Option<u64>,
    processor: Option<&AppComponentProcessor<'_>>,
    preverified_refs: Option<&HashSet<&[u8]>>,
    preverified_inline_adds: bool,
) -> Result<AppliedProposals> {
    let is_external_commit = matches!(committer, Sender::NewMemberCommit);
    let committer_leaf = match committer {
        Sender::Member(l) => Some(l),
        Sender::NewMemberCommit => None,
        _ => return Err(Error::InvalidSender),
    };

    let mut seen_refs: HashSet<&[u8]> = HashSet::with_capacity(proposals_or_refs.len());
    let mut resolved: Vec<(Sender, Proposal, bool, Option<&[u8]>)> =
        Vec::with_capacity(proposals_or_refs.len());
    for item in proposals_or_refs {
        match item {
            ProposalOrRef::Reference(r) => {
                if !seen_refs.insert(r.as_slice()) {
                    return Err(Error::DuplicateProposal);
                }
                let (sender, prop) = queue.resolve(r).ok_or(Error::InvalidProposal)?;
                prop.validate_syntax()?;
                if is_external_commit && !matches!(prop, Proposal::SelfRemove) {
                    return Err(Error::ExternalCommitError);
                }
                resolved.push((sender, prop, false, Some(r.as_slice())));
            }
            ProposalOrRef::Proposal(p) => {
                p.validate_syntax()?;
                if matches!(p.as_ref(), Proposal::Update(_) | Proposal::SelfRemove) {
                    return Err(Error::InvalidProposal);
                }
                // Draft-11 §§4.7–4.8 allow AppDataUpdate and AppEphemeral in External Commits
                if is_external_commit
                    && !matches!(
                        p.as_ref(),
                        Proposal::ExternalInit(_)
                            | Proposal::Remove(_)
                            | Proposal::PreSharedKey(_)
                            | Proposal::AppDataUpdate { .. }
                            | Proposal::AppEphemeral { .. }
                    )
                {
                    return Err(Error::ExternalCommitError);
                }
                resolved.push((committer, (**p).clone(), true, None));
            }
        }
    }

    let mut gce: Option<Vec<Extension>> = None;
    let mut app_updates: Vec<(u16, AppDataUpdateOp)> = Vec::new();
    let mut ephemerals: Vec<(u16, Vec<u8>)> = Vec::new();
    let mut raw_updates: Vec<(u32, LeafNode, Option<Vec<u8>>)> = Vec::new();
    let mut self_removes: Vec<u32> = Vec::new();
    let mut removes: Vec<u32> = Vec::new();
    let mut raw_adds: Vec<(KeyPackage, bool)> = Vec::new();
    let mut psks: Vec<PreSharedKeyId> = Vec::new();
    let mut seen_psks: HashSet<PreSharedKeyId> = HashSet::new();
    let mut resumption_init_count: usize = 0;
    let mut non_default_prop_types: Vec<u16> = Vec::new();
    let mut reinit: Option<ReInitProposal> = None;
    let mut external_init_kem: Option<Vec<u8>> = None;
    let mut path_required = resolved.is_empty() || is_external_commit;

    for (sender, prop, is_inline, pref) in resolved {
        let ptype = prop.proposal_type();
        if ptype > 7 && !non_default_prop_types.contains(&ptype) {
            non_default_prop_types.push(ptype);
        }
        if prop.requires_path() {
            path_required = true;
        }
        match prop {
            Proposal::ReInit(r) => {
                if reinit.is_some() || proposals_or_refs.len() != 1 || is_external_commit {
                    return Err(Error::ConflictingProposals);
                }
                if r.group_id == current_gc.group_id {
                    return Err(Error::ReInitError);
                }
                reinit = Some(r);
                path_required = false;
            }
            Proposal::ExternalInit(kem) => {
                if !is_external_commit || !is_inline || external_init_kem.is_some() {
                    return Err(Error::ExternalCommitError);
                }
                external_init_kem = Some(kem);
            }
            Proposal::GroupContextExtensions(exts) => {
                if gce.is_some() || is_external_commit {
                    return Err(Error::ConflictingProposals);
                }
                validate_gce_preserves_dictionary(&current_gc.extensions, &exts)?;
                gce = Some(exts);
            }
            Proposal::AppEphemeral { component_id, data } => {
                ephemerals.push((component_id, data));
            }
            Proposal::AppDataUpdate { component_id, op } => {
                app_updates.push((component_id, op));
            }
            Proposal::Update(leaf) => {
                let Sender::Member(leaf_idx) = sender else {
                    return Err(Error::InvalidSender);
                };
                if Some(leaf_idx) == committer_leaf || is_external_commit {
                    return Err(Error::ConflictingProposals);
                }
                if raw_updates.iter().any(|(l, _, _)| *l == leaf_idx) {
                    return Err(Error::ConflictingProposals);
                }
                raw_updates.push((leaf_idx, *leaf, pref.map(|s| s.to_vec())));
            }
            Proposal::SelfRemove => {
                let Sender::Member(leaf_idx) = sender else {
                    return Err(Error::InvalidSender);
                };
                if Some(leaf_idx) == committer_leaf {
                    return Err(Error::ConflictingProposals);
                }
                if self_removes.contains(&leaf_idx) {
                    return Err(Error::ConflictingProposals);
                }
                self_removes.push(leaf_idx);
            }
            Proposal::Remove(target) => {
                if Some(target) == committer_leaf {
                    return Err(Error::ConflictingProposals);
                }
                if is_external_commit && !removes.is_empty() {
                    return Err(Error::ExternalCommitError);
                }
                if removes.contains(&target) {
                    return Err(Error::ConflictingProposals);
                }
                removes.push(target);
            }
            Proposal::Add(kp) => {
                if is_external_commit {
                    return Err(Error::ExternalCommitError);
                }
                let sig_verified = if is_inline {
                    preverified_inline_adds
                } else {
                    pref.is_some_and(|r| preverified_refs.is_some_and(|s| s.contains(r)))
                };
                raw_adds.push((*kp, sig_verified));
            }
            Proposal::PreSharedKey(pid) => {
                if psks.len() >= MAX_PSKS {
                    return Err(Error::LimitExceeded);
                }
                validate_psk_id(
                    suite,
                    &current_gc.group_id,
                    current_gc.epoch,
                    is_external_commit,
                    &pid,
                )?;
                if !seen_psks.insert(pid.clone()) {
                    return Err(Error::DuplicateProposal);
                }
                if let Psk::Resumption { usage, .. } = &pid.psk
                    && matches!(usage, ResumptionPskUsage::Reinit | ResumptionPskUsage::Branch)
                {
                    resumption_init_count += 1;
                    if resumption_init_count > 1 {
                        return Err(Error::ConflictingProposals);
                    }
                }
                psks.push(pid);
            }
        }
    }

    if is_external_commit && external_init_kem.is_none() {
        return Err(Error::ExternalCommitError);
    }

    for &sr in &self_removes {
        if removes.contains(&sr) || raw_updates.iter().any(|(l, _, _)| *l == sr) {
            return Err(Error::ConflictingProposals);
        }
    }
    for &rem in &removes {
        if raw_updates.iter().any(|(l, _, _)| *l == rem) {
            return Err(Error::ConflictingProposals);
        }
    }

    // RFC 9420 §12.3 & draft-11 §§4.7–4.8: apply GroupContextExtensions FIRST and then
    // AppDataUpdate proposals to compute the resulting epoch's GroupContext.extensions before
    // validating Update and Add leaves in the same Commit (supports single-commit capability/
    // component relaxation!).
    let after_gce = gce.unwrap_or_else(|| current_gc.extensions.clone());
    let new_extensions =
        apply_app_data_updates_with_processor(&after_gce, &app_updates, processor)?;
    let ctx_reqs = ContextRequirements::parse(&new_extensions)?;

    for (leaf_idx, leaf, pref) in &raw_updates {
        let skip_sig = pref
            .as_deref()
            .is_some_and(|r| preverified_refs.is_some_and(|s| s.contains(r)));
        validate_update_leaf_inner::<P>(
            suite,
            &current_gc.group_id,
            &ctx_reqs,
            *leaf_idx,
            leaf,
            skip_sig,
        )?;
    }
    // RFC 9420 §10.1 / §12.2 (ValSem102): KeyPackage init_keys MUST be unique across all Adds
    // in a Commit and distinct from every added leaf's encryption_key.
    let mut add_init_keys: BTreeSet<&[u8]> = BTreeSet::new();
    let mut add_leaf_eks: BTreeSet<&[u8]> = BTreeSet::new();
    for (kp, skip_sig) in &raw_adds {
        validate_key_package_inner::<P>(suite, kp, &ctx_reqs, now_secs, *skip_sig)?;
        if !add_init_keys.insert(kp.init_key.as_slice()) {
            return Err(Error::DuplicateKeyInTree);
        }
        add_leaf_eks.insert(kp.leaf_node.encryption_key.as_slice());
    }
    if add_init_keys.iter().any(|ik| add_leaf_eks.contains(ik)) {
        return Err(Error::DuplicateKeyInTree);
    }

    let mut new_tree = current_tree.clone();
    let mut updated_leaves = Vec::with_capacity(raw_updates.len());
    let mut own_update_sk = None;
    for (leaf_idx, leaf, pref) in raw_updates {
        new_tree.update_leaf(leaf_idx, leaf)?;
        updated_leaves.push(leaf_idx);
        if own_leaf == Some(leaf_idx)
            && let Some(r) = pref
        {
            own_update_sk = queue.get_own_update_key(&r);
        }
    }

    let mut removed_leaves = Vec::with_capacity(self_removes.len() + removes.len());
    for sr in self_removes {
        if is_external_commit {
            new_tree.remove_leaf_raw(sr)?;
        } else {
            new_tree.remove_leaf(sr)?;
        }
        removed_leaves.push(sr);
    }
    for rem in removes {
        if is_external_commit {
            new_tree.remove_leaf_raw(rem)?;
        } else {
            new_tree.remove_leaf(rem)?;
        }
        removed_leaves.push(rem);
    }
    if is_external_commit {
        let has_any = (0..new_tree.n_leaves()).any(|l| new_tree.leaf(l).is_some());
        if has_any {
            new_tree.truncate_right_halves()?;
        } else {
            new_tree.truncate_to_empty_single();
        }
    }

    let mut added_members = Vec::with_capacity(raw_adds.len());
    let mut added_leaf_indices = Vec::with_capacity(raw_adds.len());
    let mut next_free_leaf = 0u32;
    for (kp, _) in raw_adds {
        let idx = new_tree.add_leaf_from(kp.leaf_node.clone(), &mut next_free_leaf)?;
        added_leaf_indices.push(idx);
        added_members.push((idx, kp));
    }

    new_tree.check_unique_keys()?;
    validate_tree_capabilities::<P>(suite, &new_extensions, &new_tree)?;
    // RFC 9420 §12.2: every surviving pre-existing member processing this Commit MUST advertise
    // every non-default proposal type (>7); Added and Removed leaves are exempt here
    // (external joiner's own leaf is checked in external/incoming commit handling).
    for &pt in &non_default_prop_types {
        for l in 0..current_tree.n_leaves() {
            if current_tree.leaf(l).is_some()
                && !removed_leaves.contains(&l)
                && let Some(leaf) = new_tree.leaf(l)
                && !leaf.capabilities.proposals.contains(&pt)
            {
                return Err(Error::UnsupportedProposalType(pt));
            }
        }
    }

    Ok(AppliedProposals {
        new_tree,
        new_extensions,
        added_members,
        added_leaf_indices,
        removed_leaves,
        updated_leaves,
        own_update_sk,
        psks,
        external_init_kem,
        reinit,
        ephemerals,
        non_default_prop_types,
        path_required,
    })
}

/// Compute next epoch's `GroupContext`, `EpochSecrets`, `confirmation_tag`, and `interim_transcript_hash`.
#[allow(clippy::too_many_arguments)]
pub fn finalize_epoch_transition<P: CryptoProvider>(
    suite: CipherSuite,
    prev_gc: &GroupContext,
    prev_interim_transcript_hash: &[u8],
    new_tree: &RatchetTree,
    new_extensions: Vec<Extension>,
    init_secret: &[u8],
    commit_secret: &[u8],
    psk_secret: &[u8],
    wire_format: WireFormat,
    sender: &Sender,
    authenticated_data: &[u8],
    commit: &Commit,
    signature: &[u8],
) -> Result<(GroupContext, EpochSecrets, Vec<u8>, Vec<u8>)> {
    let next_epoch = prev_gc.epoch.checked_add(1).ok_or(Error::RevisionOverflow)?;
    let commit_bytes = commit.to_bytes()?;
    let confirmed_transcript_hash = compute_confirmed_transcript_hash::<P>(
        suite,
        prev_interim_transcript_hash,
        wire_format,
        &prev_gc.group_id,
        prev_gc.epoch,
        sender,
        authenticated_data,
        ContentType::Commit,
        &commit_bytes,
        signature,
    )?;
    let new_tree_hash = new_tree.tree_hash::<P>(suite)?;
    let new_gc = GroupContext {
        version: ProtocolVersion::Mls10,
        cipher_suite: suite,
        group_id: prev_gc.group_id.clone(),
        epoch: next_epoch,
        tree_hash: new_tree_hash,
        confirmed_transcript_hash: confirmed_transcript_hash.clone(),
        extensions: new_extensions,
    };
    let new_gc_bytes = new_gc.to_bytes()?;
    let epoch_secrets = EpochSecrets::derive::<P>(
        suite,
        init_secret,
        commit_secret,
        psk_secret,
        &new_gc_bytes,
    )?;
    let confirmation_tag = compute_confirmation_tag::<P>(
        suite,
        epoch_secrets.confirmation_key.as_slice(),
        &confirmed_transcript_hash,
    )?;
    let interim_transcript_hash =
        compute_interim_transcript_hash::<P>(suite, &confirmed_transcript_hash, &confirmation_tag)?;
    Ok((
        new_gc,
        epoch_secrets,
        confirmation_tag,
        interim_transcript_hash,
    ))
}
