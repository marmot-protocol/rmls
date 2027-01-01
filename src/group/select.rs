//! RFC 9420 §12.2 & draft-11 §6.3.1 conflict-tolerant pending proposal selection for `create_commit`.
//! Validates pending proposals against the resulting commit state so uncommittable or stale
//! pending proposals are cleanly skipped and reported in `skipped_proposal_refs` instead of
//! deadlocking `create_commit`.

use std::collections::{BTreeSet, HashSet};

use crate::commit::{
    AppliedProposals, apply_commit_proposals, apply_commit_proposals_inner,
    verify_key_package_crypto, verify_update_leaf_crypto,
};
use crate::crypto::CryptoProvider;
use crate::extensions::{
    AppComponentProcessor, AppDataUpdateOp, COMP_APP_COMPONENTS, COMP_SAFE_AAD, ExtensionSite,
    decode_dictionary, find_extension,
};
use crate::proposals::{PendingProposal, Proposal, ProposalOrRef, ProposalQueue};
use crate::tree::RatchetTree;
use crate::types::{
    CipherSuite, Error, Extension, GroupContext, Node, PreSharedKeyId, Result, SecretBytes, Sender,
};

fn check_psks_available(
    psks: &[PreSharedKeyId],
    psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
) -> Result<()> {
    for pid in psks {
        if psk_lookup(pid).is_none() {
            return Err(Error::MissingPsk);
        }
    }
    Ok(())
}

fn proposal_priority(p: &Proposal) -> u8 {
    match p {
        Proposal::SelfRemove => 0,
        Proposal::Remove(_) => 1,
        Proposal::GroupContextExtensions(_) => 2,
        Proposal::AppDataUpdate {
            component_id: COMP_APP_COMPONENTS | COMP_SAFE_AAD,
            ..
        } => 3,
        Proposal::Update(_) => 4,
        Proposal::Add(_) => 5,
        Proposal::AppDataUpdate { .. } => 6,
        Proposal::AppEphemeral { .. } => 7,
        Proposal::PreSharedKey(_) => 8,
        Proposal::ReInit(_) => 9,
        Proposal::ExternalInit(_) => 10,
    }
}

/// Select valid, non-conflicting pending proposal references alongside `inline_proposals`,
/// returning `(selected_refs_and_inline_props, applied_result, skipped_pending_refs)`.
/// - Draft-11 §6.3.1: pending `SelfRemove` from another member ALWAYS takes precedence over a
///   conflicting inline or pending `Remove` for the same leaf.
/// - Fast path validates once; if any pending proposal fails against the resulting epoch state
///   (e.g. unsupported ext/cred/proposal cap, duplicate Add/Update key, expired KP, missing PSK,
///   undeclared component, or opted-out outsider Add), falls back to greedy per-proposal filtering.
#[allow(clippy::too_many_arguments)]
pub(crate) fn select_and_apply_commit_proposals<P: CryptoProvider>(
    suite: CipherSuite,
    own_leaf: u32,
    group_context: &GroupContext,
    tree: &RatchetTree,
    queue: &ProposalQueue,
    inline_proposals: Vec<Proposal>,
    include_pending: bool,
    allow_new_member_proposals: bool,
    max_leaf_lifetime: Option<u64>,
    now_secs: Option<u64>,
    processor: Option<&AppComponentProcessor<'_>>,
    psk_lookup: &dyn Fn(&PreSharedKeyId) -> Option<SecretBytes>,
) -> Result<(Vec<ProposalOrRef>, AppliedProposals, Vec<Vec<u8>>)> {
    // Reject inline Add proposals exceeding local max_leaf_lifetime upfront (F-30).
    for p in &inline_proposals {
        if let Proposal::Add(kp) = p {
            super::check_leaf_lifetime_span(&kp.leaf_node, max_leaf_lifetime)?;
        }
    }
    let pending = &queue.pending;
    let mut skipped_proposal_refs: Vec<Vec<u8>> = Vec::new();
    let inline_has_reinit = inline_proposals
        .iter()
        .any(|p| matches!(p, Proposal::ReInit(_)));

    if !include_pending {
        // Draft-11 §6.3.1: When creating a Commit (unless ReInit), every queued SelfRemove
        // from another member MUST be included (inline Remove does NOT supersede SelfRemove!).
        let is_reinit = inline_proposals.len() == 1 && inline_has_reinit;
        if !is_reinit {
            let uncovered_sr = pending.iter().any(|p| {
                matches!(p.proposal, Proposal::SelfRemove)
                    && matches!(p.sender, Sender::Member(l) if l != own_leaf)
            });
            if uncovered_sr {
                return Err(Error::MissingSelfRemove);
            }
        }
        let refs_and_props: Vec<ProposalOrRef> = inline_proposals
            .into_iter()
            .map(|p| ProposalOrRef::Proposal(Box::new(p)))
            .collect();
        let applied = apply_commit_proposals::<P>(
            suite,
            group_context,
            tree,
            queue,
            Sender::Member(own_leaf),
            Some(own_leaf),
            &refs_and_props,
            now_secs,
            processor,
        )?;
        check_psks_available(&applied.psks, psk_lookup)?;
        return Ok((refs_and_props, applied, skipped_proposal_refs));
    }

    // Collect pending SelfRemove leaves (from other members) FIRST: draft-11 §6.3.1 mandates
    // pending SelfRemove takes precedence over any Remove (inline OR pending) for the same leaf!
    let mut pending_self_remove_leaves: Vec<u32> = Vec::new();
    if !inline_has_reinit {
        for p in pending {
            if matches!(p.proposal, Proposal::SelfRemove)
                && let Sender::Member(l) = p.sender
                && l != own_leaf
                && !pending_self_remove_leaves.contains(&l)
            {
                pending_self_remove_leaves.push(l);
            }
        }
    }

    // Filter out any inline Remove(L) superseded by a pending SelfRemove(L)
    let effective_inline: Vec<Proposal> = inline_proposals
        .into_iter()
        .filter(|p| {
            !matches!(p, Proposal::Remove(l) if pending_self_remove_leaves.contains(l))
        })
        .collect();

    let inline_removes: Vec<u32> = effective_inline
        .iter()
        .filter_map(|p| match p {
            Proposal::Remove(l) => Some(*l),
            _ => None,
        })
        .collect();
    let inline_has_gce = effective_inline
        .iter()
        .any(|p| matches!(p, Proposal::GroupContextExtensions(_)));

    let mut removed_targets = inline_removes.clone();
    for &l in &pending_self_remove_leaves {
        if !removed_targets.contains(&l) {
            removed_targets.push(l);
        }
    }
    let mut latest_update_idx: Vec<(u32, usize)> = Vec::new();
    for (idx, p) in pending.iter().enumerate() {
        match (&p.proposal, p.sender) {
            (Proposal::Remove(l), _) if *l != own_leaf => {
                if !removed_targets.contains(l) {
                    removed_targets.push(*l);
                }
            }
            (Proposal::Update(_), Sender::Member(l)) if l != own_leaf => {
                if let Some(slot) = latest_update_idx.iter_mut().find(|(k, _)| *k == l) {
                    slot.1 = idx;
                } else {
                    latest_update_idx.push((l, idx));
                }
            }
            _ => {}
        }
    }

    // Track active tree keys + inline Adds ONLY when a queued Add exists (avoids ~3.5 MiB of key
    // copies on 1,000-member non-Add commits with include_pending = true, #43).
    let mut active_eks: BTreeSet<Vec<u8>> = BTreeSet::new();
    let mut active_sks: BTreeSet<Vec<u8>> = BTreeSet::new();
    let mut active_init_keys: BTreeSet<Vec<u8>> = BTreeSet::new();
    if !inline_has_reinit && pending.iter().any(|p| matches!(p.proposal, Proposal::Add(_))) {
        for (idx, maybe_node) in tree.nodes().iter().enumerate() {
            match maybe_node.as_deref() {
                Some(Node::Leaf(l)) => {
                    let leaf_i = (idx / 2) as u32;
                    if !removed_targets.contains(&leaf_i) {
                        active_eks.insert(l.encryption_key.clone());
                        active_sks.insert(l.signature_key.clone());
                    }
                }
                Some(Node::Parent(p)) => {
                    active_eks.insert(p.encryption_key.clone());
                }
                None => {}
            }
        }
        for p in &effective_inline {
            if let Proposal::Add(kp) = p {
                active_eks.insert(kp.leaf_node.encryption_key.clone());
                active_sks.insert(kp.leaf_node.signature_key.clone());
                active_init_keys.insert(kp.init_key.clone());
            }
        }
    }

    // Track AppDataUpdate component states (mandatory draft-11 §4.7 conflict/presence rules
    // apply even when a custom AppComponentProcessor is installed!)
    let existing_dict_ids: BTreeSet<u16> =
        find_extension(&group_context.extensions, Extension::APP_DATA_DICTIONARY)
            .and_then(|b| decode_dictionary(b, ExtensionSite::GroupContext).ok())
            .map(|d| d.into_iter().map(|c| c.component_id).collect())
            .unwrap_or_default();
    let mut app_removed_ids: BTreeSet<u16> = BTreeSet::new();
    let mut app_updated_ids: BTreeSet<u16> = BTreeSet::new();
    for p in &effective_inline {
        if let Proposal::AppDataUpdate { component_id, op } = p {
            match op {
                AppDataUpdateOp::Remove => {
                    app_removed_ids.insert(*component_id);
                }
                AppDataUpdateOp::Update(_) => {
                    app_updated_ids.insert(*component_id);
                }
            }
        }
    }

    let mut emitted_removes: Vec<u32> = inline_removes;
    let mut emitted_gce = inline_has_gce;
    let mut emitted_psks: Vec<PreSharedKeyId> = effective_inline
        .iter()
        .filter_map(|p| match p {
            Proposal::PreSharedKey(id) => Some(id.clone()),
            _ => None,
        })
        .collect();

    let mut selected_pending: Vec<&PendingProposal> = Vec::new();
    if inline_has_reinit {
        for p in pending {
            skipped_proposal_refs.push(p.reference.clone());
        }
    } else {
        for (idx, p) in pending.iter().enumerate() {
            if p.sender == Sender::NewMemberProposal && !allow_new_member_proposals {
                skipped_proposal_refs.push(p.reference.clone());
                continue;
            }
            if p.sender == Sender::Member(own_leaf)
                && matches!(p.proposal, Proposal::SelfRemove | Proposal::Update(_))
            {
                skipped_proposal_refs.push(p.reference.clone());
                continue;
            }
            let mut include = false;
            match (&p.proposal, p.sender) {
                (Proposal::ReInit(_), _) => {
                    if pending.len() == 1 && effective_inline.is_empty() {
                        include = true;
                    }
                }
                (Proposal::SelfRemove, Sender::Member(l)) => {
                    if !emitted_removes.contains(&l) {
                        emitted_removes.push(l);
                        include = true;
                    }
                }
                (Proposal::Remove(l), _) => {
                    if *l != own_leaf
                        && !emitted_removes.contains(l)
                        && !pending_self_remove_leaves.contains(l)
                    {
                        emitted_removes.push(*l);
                        include = true;
                    }
                }
                (Proposal::Update(_), Sender::Member(l)) => {
                    let is_latest = latest_update_idx
                        .iter()
                        .any(|&(k, li)| k == l && li == idx);
                    if is_latest && !removed_targets.contains(&l) {
                        include = true;
                    }
                }
                (Proposal::Add(kp), _) => {
                    let span_ok = super::check_leaf_lifetime_span(&kp.leaf_node, max_leaf_lifetime).is_ok();
                    let dup_ek = active_eks.contains(&kp.leaf_node.encryption_key)
                        || active_init_keys.contains(&kp.leaf_node.encryption_key);
                    let dup_sk = active_sks.contains(&kp.leaf_node.signature_key);
                    let dup_ik = active_init_keys.contains(&kp.init_key)
                        || active_eks.contains(&kp.init_key);
                    if span_ok && !dup_ek && !dup_sk && !dup_ik {
                        active_eks.insert(kp.leaf_node.encryption_key.clone());
                        active_sks.insert(kp.leaf_node.signature_key.clone());
                        active_init_keys.insert(kp.init_key.clone());
                        include = true;
                    }
                }
                (Proposal::GroupContextExtensions(_), _) => {
                    if !emitted_gce {
                        emitted_gce = true;
                        include = true;
                    }
                }
                (Proposal::AppDataUpdate { component_id, op }, _) => match op {
                    AppDataUpdateOp::Remove => {
                        if existing_dict_ids.contains(component_id)
                            && !app_removed_ids.contains(component_id)
                            && !app_updated_ids.contains(component_id)
                        {
                            app_removed_ids.insert(*component_id);
                            include = true;
                        }
                    }
                    AppDataUpdateOp::Update(_) => {
                        if !app_removed_ids.contains(component_id) {
                            app_updated_ids.insert(*component_id);
                            include = true;
                        }
                    }
                },
                (Proposal::PreSharedKey(pid), _) => {
                    if !emitted_psks.contains(pid) && psk_lookup(pid).is_some() {
                        emitted_psks.push(pid.clone());
                        include = true;
                    }
                }
                _ => include = true,
            }
            if include {
                selected_pending.push(p);
            } else {
                skipped_proposal_refs.push(p.reference.clone());
            }
        }
    }

    let build_list = |kept: &[&PendingProposal], inline: &[Proposal]| -> Vec<ProposalOrRef> {
        let mut out = Vec::with_capacity(kept.len() + inline.len());
        for p in kept {
            out.push(ProposalOrRef::Reference(p.reference.clone()));
        }
        for p in inline {
            out.push(ProposalOrRef::Proposal(Box::new(p.clone())));
        }
        out
    };

    // Fast path: try all structurally selected pending proposals + inline proposals in one pass!
    let fast_list = build_list(&selected_pending, &effective_inline);
    let fast_res = apply_commit_proposals::<P>(
        suite,
        group_context,
        tree,
        queue,
        Sender::Member(own_leaf),
        Some(own_leaf),
        &fast_list,
        now_secs,
        processor,
    )
    .and_then(|ap| {
        check_psks_available(&ap.psks, psk_lookup)?;
        Ok(ap)
    });

    match fast_res {
        Ok(applied) => Ok((fast_list, applied, skipped_proposal_refs)),
        Err(err) if selected_pending.is_empty() => Err(err),
        Err(_) => {
            // Greedy resulting-state fallback: include mandatory pending SelfRemoves alongside
            // effective inline proposals in the base list FIRST. If that base alone fails
            // (e.g., an inline AppDataUpdate requires a component not supported by a peer whose
            // pending Remove is in `other_pending`, or depends on a pending declaration update),
            // seed with pending Removes + declaration AppDataUpdates first (F-19)!
            // Pre-verify cryptographic signatures of all candidate Add/Update proposals ONCE
            // before entering the greedy fallback (eliminates O(P^2) ML-DSA-44 DoS!).
            for p in &effective_inline {
                if let Proposal::Add(kp) = p {
                    verify_key_package_crypto::<P>(suite, kp)?;
                }
            }
            let mut verified_refs: HashSet<&[u8]> =
                HashSet::with_capacity(selected_pending.len());
            let mut filtered_pending: Vec<&PendingProposal> =
                Vec::with_capacity(selected_pending.len());
            for p in selected_pending {
                let crypto_ok = match (&p.proposal, p.sender) {
                    (Proposal::Add(kp), _) => verify_key_package_crypto::<P>(suite, kp).is_ok(),
                    (Proposal::Update(leaf), Sender::Member(l)) => {
                        verify_update_leaf_crypto::<P>(suite, &group_context.group_id, l, leaf)
                            .is_ok()
                    }
                    _ => true,
                };
                if crypto_ok {
                    if matches!(p.proposal, Proposal::Add(_) | Proposal::Update(_)) {
                        verified_refs.insert(p.reference.as_slice());
                    }
                    filtered_pending.push(p);
                } else {
                    skipped_proposal_refs.push(p.reference.clone());
                }
            }

            let (selected_srs, mut other_pending): (Vec<&PendingProposal>, Vec<&PendingProposal>) =
                filtered_pending
                    .into_iter()
                    .partition(|p| matches!(p.proposal, Proposal::SelfRemove));
            other_pending.sort_by_key(|p| proposal_priority(&p.proposal));

            let try_apply = |kept: &[&PendingProposal]| -> Result<AppliedProposals> {
                let list = build_list(kept, &effective_inline);
                let ap = apply_commit_proposals_inner::<P>(
                    suite,
                    group_context,
                    tree,
                    queue,
                    Sender::Member(own_leaf),
                    Some(own_leaf),
                    &list,
                    now_secs,
                    processor,
                    Some(&verified_refs),
                    true,
                )?;
                check_psks_available(&ap.psks, psk_lookup)?;
                Ok(ap)
            };

            let mut kept: Vec<&PendingProposal> =
                Vec::with_capacity(selected_srs.len() + other_pending.len());
            kept.extend(selected_srs);

            let (mut cur_applied, remaining) = match try_apply(&kept) {
                Ok(ap) => (ap, other_pending),
                Err(_) => {
                    // Stage 1 (F-19): admit pending Removes first so an unrelated invalid
                    // pending GCE/declaration cannot abort a valid inline proposal that only
                    // needed a pending Remove to succeed.
                    let (pending_removes, non_removes): (
                        Vec<&PendingProposal>,
                        Vec<&PendingProposal>,
                    ) = other_pending
                        .into_iter()
                        .partition(|p| matches!(p.proposal, Proposal::Remove(_)));
                    kept.extend(pending_removes);
                    if let Ok(ap) = try_apply(&kept) {
                        (ap, non_removes)
                    } else {
                        // Stage 2: an inline proposal may depend on a pending GCE or component
                        // declaration. Try each declaration seed individually so one invalid
                        // pending GCE never poisons valid seeds!
                        let (decl_seeds, rest): (Vec<&PendingProposal>, Vec<&PendingProposal>) =
                            non_removes.into_iter().partition(|p| {
                                matches!(
                                    p.proposal,
                                    Proposal::GroupContextExtensions(_)
                                        | Proposal::AppDataUpdate {
                                            component_id: COMP_APP_COMPONENTS | COMP_SAFE_AAD,
                                            ..
                                        }
                                )
                            });
                        let mut found: Option<AppliedProposals> = None;
                        let mut unused_decls: Vec<&PendingProposal> = Vec::new();
                        for seed in decl_seeds {
                            if found.is_some() {
                                unused_decls.push(seed);
                                continue;
                            }
                            kept.push(seed);
                            match try_apply(&kept) {
                                Ok(ap) => found = Some(ap),
                                Err(_) => {
                                    kept.pop();
                                    unused_decls.push(seed);
                                }
                            }
                        }
                        let ap = match found {
                            Some(ap) => ap,
                            None => {
                                // Joint dependency fallback: admit only individually valid
                                // declaration seeds (skipping any invalid pending GCE).
                                let mut still_unused = Vec::new();
                                for seed in unused_decls {
                                    let single = [ProposalOrRef::Reference(seed.reference.clone())];
                                    let ok = apply_commit_proposals::<P>(
                                        suite,
                                        group_context,
                                        tree,
                                        queue,
                                        Sender::Member(own_leaf),
                                        Some(own_leaf),
                                        &single,
                                        now_secs,
                                        processor,
                                    )
                                    .is_ok();
                                    if ok {
                                        kept.push(seed);
                                    } else {
                                        still_unused.push(seed);
                                    }
                                }
                                unused_decls = still_unused;
                                try_apply(&kept)?
                            }
                        };
                        unused_decls.extend(rest);
                        (ap, unused_decls)
                    }
                }
            };

            // Left-to-right greedy admission; contiguous anti-monotonic Add / PreSharedKey runs
            // use batch bisection (exact same left-to-right precedence in O(B log P) calls).
            let mut idx = 0usize;
            while idx < remaining.len() {
                let is_add = matches!(remaining[idx].proposal, Proposal::Add(_));
                let is_psk = matches!(remaining[idx].proposal, Proposal::PreSharedKey(_));
                if is_add || is_psk {
                    let start = idx;
                    while idx < remaining.len()
                        && ((is_add && matches!(remaining[idx].proposal, Proposal::Add(_)))
                            || (is_psk
                                && matches!(remaining[idx].proposal, Proposal::PreSharedKey(_))))
                    {
                        idx += 1;
                    }
                    accept_monotonic_run(
                        &remaining[start..idx],
                        &mut kept,
                        &mut cur_applied,
                        &mut skipped_proposal_refs,
                        &try_apply,
                    );
                } else {
                    let cand = remaining[idx];
                    kept.push(cand);
                    match try_apply(&kept) {
                        Ok(ap) => cur_applied = ap,
                        Err(_) => {
                            kept.pop();
                            skipped_proposal_refs.push(cand.reference.clone());
                        }
                    }
                    idx += 1;
                }
            }
            let final_list = build_list(&kept, &effective_inline);
            Ok((final_list, cur_applied, skipped_proposal_refs))
        }
    }
}

/// Admit anti-monotonic proposals (`Add` or `PreSharedKey`) in exact left-to-right greedy order
/// using divide-and-conquer batch probing (`O(B log P)` `apply` calls for a few `B` rejections,
/// bounded by at most `2P - 1` calls if every item is rejected, with `O(P)` total signature work).
fn accept_monotonic_run<'a>(
    slice: &[&'a PendingProposal],
    kept: &mut Vec<&'a PendingProposal>,
    cur_applied: &mut AppliedProposals,
    skipped: &mut Vec<Vec<u8>>,
    try_apply: &dyn Fn(&[&PendingProposal]) -> Result<AppliedProposals>,
) {
    if slice.is_empty() {
        return;
    }
    let base_len = kept.len();
    kept.extend_from_slice(slice);
    if let Ok(ap) = try_apply(kept) {
        *cur_applied = ap;
        return;
    }
    kept.truncate(base_len);
    if slice.len() == 1 {
        skipped.push(slice[0].reference.clone());
        return;
    }
    let mid = slice.len() / 2;
    accept_monotonic_run(&slice[..mid], kept, cur_applied, skipped, try_apply);
    accept_monotonic_run(&slice[mid..], kept, cur_applied, skipped, try_apply);
}
