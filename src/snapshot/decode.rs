//! Snapshot v2 decoder & validator (fast HMAC-trusted `restore` + strict `restore_verified`).

use std::sync::Arc;
use zeroize::Zeroize as _;

use crate::codec::{Decode, Reader};
use crate::commit::validate_incoming_proposal;
use crate::crypto::{CryptoProvider, ct_eq, ct_is_zero};
use crate::extensions::{ExtensionSite, validate_extensions};
use crate::hpke;
use crate::key_schedule::ActiveEpochSecrets;
use crate::proposals::{
    MAX_PENDING_PER_SENDER, PendingProposal, Proposal, ProposalQueue, ReInitProposal,
};
use crate::secret_tree::RatchetLimits;
use crate::tree::{PrivateTreeKeys, RatchetTree};
use crate::tree_math;
use crate::types::{
    CipherSuite, Error, GroupContext, MAX_EXTENSIONS, Result, SecretArray, SecretBytes, Sender,
    WireFormat,
};

use super::secrets::{decode_active_epoch_secrets, decode_secret_tree};
use super::{
    MAX_FORWARD_GAP_LIMIT, MAX_PAST_EPOCHS_LIMIT, MAX_PRIVATE_TREE_KEYS, MAX_SKIPPED_KEYS_LIMIT,
    MAX_SNAPSHOT_BYTES, META_FLAG_ALLOW_NEW_MEMBER_PROPOSALS, META_FLAG_EVICTED,
    META_FLAG_SUSPENDED, META_FLAGS_MASK, PastEpochMember, PastEpochState, SNAPSHOT_MAGIC,
    SNAPSHOT_VERSION, SnapshotData, TAG_EPOCH_SECRETS, TAG_GROUP_CONTEXT, TAG_INTERIM_TRANSCRIPT,
    TAG_META, TAG_PAST_EPOCHS, TAG_PENDING_UPDATE_KEYS, TAG_PRIVATE_TREE_KEYS, TAG_PROPOSAL_QUEUE,
    TAG_RATCHET_TREE, TAG_SECRET_TREE, TAG_SIG_SEED, TAG_SUSPENDED_REINIT, TLV_CRITICAL_BIT,
    verify_snapshot_mac,
};

pub(crate) struct SnapshotHeader<'a> {
    pub(crate) suite: CipherSuite,
    pub(crate) group_id: &'a [u8],
    pub(crate) epoch: u64,
    pub(crate) revision: u64,
    pub(crate) tlv_bytes: &'a [u8],
}

pub(crate) fn parse_snapshot_header<'a>(
    payload: &'a [u8],
    expected_group_id: Option<&[u8]>,
    min_revision: u64,
) -> Result<SnapshotHeader<'a>> {
    let mut r = Reader::new(payload);
    let magic = r.read_fixed::<4>()?;
    if &magic != SNAPSHOT_MAGIC {
        return Err(Error::InvalidSnapshot);
    }
    let version = r.read_u16()?;
    if version != SNAPSHOT_VERSION {
        return Err(Error::InvalidSnapshot);
    }
    let suite = CipherSuite::decode(&mut r)?;
    let hdr_group_id = r.read_opaque_slice()?;
    if hdr_group_id.is_empty() {
        return Err(Error::InvalidSnapshot);
    }
    let hdr_epoch = r.read_u64()?;
    let revision = r.read_u64()?;

    if let Some(exp_gid) = expected_group_id
        && hdr_group_id != exp_gid
    {
        return Err(Error::GroupIdMismatch);
    }
    if revision < min_revision {
        return Err(Error::SnapshotRevisionRollback);
    }

    let tlv_bytes = r.read_opaque_slice_bounded(MAX_SNAPSHOT_BYTES)?;
    r.finish()?;
    Ok(SnapshotHeader {
        suite,
        group_id: hdr_group_id,
        epoch: hdr_epoch,
        revision,
        tlv_bytes,
    })
}

pub(crate) fn parse_snapshot_tlv_frame(tlv_bytes: &[u8]) -> Result<Vec<(u16, &[u8])>> {
    let mut tlv_sub = Reader::new(tlv_bytes);
    let mut entries = Vec::new();
    let mut prev_crit_tag: Option<u16> = None;
    let mut prev_opt_tag: Option<u16> = None;
    let mut seen_optional = false;

    while !tlv_sub.is_empty() {
        if entries.len() >= MAX_EXTENSIONS {
            return Err(Error::LimitExceeded);
        }
        let tag = tlv_sub.read_u16()?;
        let val = tlv_sub.read_opaque_slice_bounded(MAX_SNAPSHOT_BYTES)?;

        if (tag & TLV_CRITICAL_BIT) != 0 {
            if seen_optional {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
            if let Some(prev) = prev_crit_tag
                && tag <= prev
            {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
            prev_crit_tag = Some(tag);
        } else {
            if tag == 0 {
                return Err(Error::ZeroIdNotAllowed);
            }
            seen_optional = true;
            if let Some(prev) = prev_opt_tag
                && tag <= prev
            {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
            prev_opt_tag = Some(tag);
        }
        entries.push((tag, val));
    }
    Ok(entries)
}

pub(crate) fn parse_snapshot_meta(
    val: &[u8],
) -> Result<(u32, bool, bool, bool, RatchetLimits, usize)> {
    let mut mr = Reader::new(val);
    let own_leaf = mr.read_u32()?;
    let flags = mr.read_u8()?;
    if (flags & !META_FLAGS_MASK) != 0 {
        return Err(Error::InvalidSnapshot);
    }
    let suspended = (flags & META_FLAG_SUSPENDED) != 0;
    let evicted = (flags & META_FLAG_EVICTED) != 0;
    let allow_nmp = (flags & META_FLAG_ALLOW_NEW_MEMBER_PROPOSALS) != 0;
    let max_forward_app = mr.read_u32()?;
    let max_forward_handshake = mr.read_u32()?;
    let max_skipped_keys = mr.read_u32()? as usize;
    let max_past_epochs = mr.read_u32()? as usize;
    mr.finish()?;
    if max_skipped_keys > MAX_SKIPPED_KEYS_LIMIT
        || max_past_epochs > MAX_PAST_EPOCHS_LIMIT
        || max_forward_app > MAX_FORWARD_GAP_LIMIT
        || max_forward_handshake > MAX_FORWARD_GAP_LIMIT
    {
        return Err(Error::InvalidSnapshot);
    }
    Ok((
        own_leaf,
        suspended,
        evicted,
        allow_nmp,
        RatchetLimits {
            max_forward_app,
            max_forward_handshake,
            max_skipped_keys,
        },
        max_past_epochs,
    ))
}

pub(crate) fn decode_snapshot_inner<P: CryptoProvider, const VERIFY_FULL: bool>(
    bytes: &[u8],
    storage_mac_key: &[u8; 32],
    aad: &[u8],
    expected_group_id: Option<&[u8]>,
    min_revision: u64,
) -> Result<Box<SnapshotData>> {
    if bytes.len() < 32 + 4 + 2 + 2 || bytes.len() > MAX_SNAPSHOT_BYTES {
        return Err(Error::InvalidSnapshot);
    }
    let (payload, mac) = bytes.split_at(bytes.len() - 32);
    verify_snapshot_mac::<P>(payload, mac, storage_mac_key, aad)?;

    let hdr = parse_snapshot_header(payload, expected_group_id, min_revision)?;
    let suite = hdr.suite;
    let hdr_group_id = hdr.group_id;
    let hdr_epoch = hdr.epoch;
    let revision = hdr.revision;
    let tlv_entries = parse_snapshot_tlv_frame(hdr.tlv_bytes)?;

    let mut meta: Option<(u32, bool, bool, bool, RatchetLimits, usize)> = None;
    let mut group_context: Option<GroupContext> = None;
    let mut interim_transcript_hash: Option<Vec<u8>> = None;
    let mut tree: Option<RatchetTree> = None;
    let mut epoch_secrets: Option<ActiveEpochSecrets> = None;
    let mut secret_tree_raw: Option<&[u8]> = None;
    let mut sig_seed: Option<SecretArray<32>> = None;
    let mut private_keys: Option<PrivateTreeKeys> = None;
    let mut queue_raw: Option<&[u8]> = None;
    let mut past_epochs_raw: Option<&[u8]> = None;
    let mut suspended_reinit: Option<ReInitProposal> = None;
    let mut pending_update_keys_raw: Option<&[u8]> = None;
    let mut unknown_optional_tlvs: Vec<(u16, Vec<u8>)> = Vec::new();

    for (tag, val) in tlv_entries {
        if (tag & TLV_CRITICAL_BIT) != 0 {
            match tag {
                TAG_META => {
                    meta = Some(parse_snapshot_meta(val)?);
                }
                TAG_GROUP_CONTEXT => {
                    group_context = Some(GroupContext::from_bytes(val)?);
                }
                TAG_INTERIM_TRANSCRIPT => {
                    if val.len() != suite.hash_len() {
                        return Err(Error::InvalidSnapshot);
                    }
                    interim_transcript_hash = Some(val.to_vec());
                }
                TAG_RATCHET_TREE => {
                    tree = Some(RatchetTree::decode_wire(val)?);
                }
                TAG_EPOCH_SECRETS => {
                    epoch_secrets = Some(decode_active_epoch_secrets(suite, val)?);
                }
                TAG_SECRET_TREE => {
                    secret_tree_raw = Some(val);
                }
                TAG_SIG_SEED => {
                    sig_seed = Some(SecretArray::<32>::from_slice(val)?);
                }
                TAG_PRIVATE_TREE_KEYS => {
                    let mut kr = Reader::new(val);
                    let mut pks = PrivateTreeKeys::new();
                    let mut prev_node: Option<u32> = None;
                    while !kr.is_empty() {
                        if pks.keys.len() >= MAX_PRIVATE_TREE_KEYS {
                            return Err(Error::NonCanonicalSnapshotSlot);
                        }
                        let node = kr.read_u32()?;
                        if let Some(pn) = prev_node
                            && node <= pn
                        {
                            return Err(Error::NonCanonicalSnapshotSlot);
                        }
                        prev_node = Some(node);
                        let mut sk_arr = kr.read_fixed::<32>()?;
                        let sk = Box::new(SecretArray::from_slice(&sk_arr)?);
                        sk_arr.zeroize();
                        pks.keys.push((node, sk));
                    }
                    private_keys = Some(pks);
                }
                TAG_PROPOSAL_QUEUE => {
                    queue_raw = Some(val);
                }
                TAG_PAST_EPOCHS => {
                    past_epochs_raw = Some(val);
                }
                TAG_SUSPENDED_REINIT => {
                    let rprop = ReInitProposal::from_bytes(val)?;
                    Proposal::ReInit(rprop.clone()).validate_syntax()?;
                    suspended_reinit = Some(rprop);
                }
                TAG_PENDING_UPDATE_KEYS => {
                    if val.is_empty() {
                        return Err(Error::NonCanonicalSnapshotSlot);
                    }
                    pending_update_keys_raw = Some(val);
                }
                unknown => return Err(Error::UnknownCriticalTlv(unknown)),
            }
        } else {
            unknown_optional_tlvs.push((tag, val.to_vec()));
        }
    }

    let (own_leaf, suspended, evicted, allow_new_member_proposals, limits, max_past_epochs) =
        meta.ok_or(Error::InvalidSnapshot)?;
    if suspended != suspended_reinit.is_some() || (evicted && suspended) {
        return Err(Error::InvalidSnapshot);
    }
    let group_context = group_context.ok_or(Error::InvalidSnapshot)?;
    if group_context.cipher_suite != suite
        || group_context.group_id != hdr_group_id
        || group_context.epoch != hdr_epoch
    {
        return Err(Error::InvalidSnapshot);
    }
    validate_extensions(&group_context.extensions, ExtensionSite::GroupContext)?;

    let interim_transcript_hash = interim_transcript_hash.ok_or(Error::InvalidSnapshot)?;
    let mut tree = tree.ok_or(Error::InvalidSnapshot)?;
    if own_leaf >= tree.n_leaves() {
        return Err(Error::InvalidSnapshot);
    }
    tree.validate_structure_for_suite(suite)?;
    if !ct_eq(
        &tree.compute_and_cache_tree_hash::<P>(suite)?,
        &group_context.tree_hash,
    ) {
        return Err(Error::InvalidTreeHash);
    }
    if VERIFY_FULL {
        let cth_ok = if group_context.epoch == 0 {
            group_context.confirmed_transcript_hash.is_empty()
        } else {
            group_context.confirmed_transcript_hash.len() == suite.hash_len()
        };
        if !cth_ok {
            return Err(Error::InvalidSnapshot);
        }
        tree.validate::<P>(suite, &group_context.group_id)?;
    }
    let own_leaf_node = tree.leaf(own_leaf).ok_or(Error::InvalidSnapshot)?;

    let sig_seed = sig_seed.ok_or(Error::InvalidSnapshot)?;
    let private_keys = private_keys.ok_or(Error::InvalidSnapshot)?;
    let own_node = tree_math::leaf_to_node(own_leaf)?;
    if evicted {
        if !private_keys.keys.is_empty() || !ct_is_zero(sig_seed.as_array()) {
            return Err(Error::InvalidSnapshot);
        }
    } else {
        if private_keys.get(own_node).is_none() {
            return Err(Error::InvalidSnapshot);
        }
        let mut own_path = tree_math::direct_path(own_node, tree.n_leaves())?;
        own_path.insert(0, own_node);
        for (node, _) in &private_keys.keys {
            if !own_path.contains(node) || tree.node_encryption_key(*node).is_none() {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
        }
        // Fast trusted HMAC `restore()` skips redundant 11x PQ keygens; `restore_verified()` checks ALL!
        if VERIFY_FULL {
            validate_extensions(&own_leaf_node.extensions, ExtensionSite::LeafNode)?;
            let expected_sig_pk = P::sig_public_key(suite, sig_seed.as_array());
            if !ct_eq(&own_leaf_node.signature_key, &expected_sig_pk) {
                return Err(Error::InvalidSnapshot);
            }
            for (node, sk) in &private_keys.keys {
                let tree_pk = tree
                    .node_encryption_key(*node)
                    .ok_or(Error::NonCanonicalSnapshotSlot)?;
                let derived_pk = hpke::public_from_private::<P>(suite, sk.as_array())?;
                if !ct_eq(&derived_pk, tree_pk) {
                    return Err(Error::InvalidSnapshot);
                }
            }
        }
    }

    let epoch_secrets = epoch_secrets.ok_or(Error::InvalidSnapshot)?;
    if evicted {
        let all_zero = ct_is_zero(epoch_secrets.sender_data_secret.as_slice())
            & ct_is_zero(epoch_secrets.exporter_secret.as_slice())
            & ct_is_zero(epoch_secrets.epoch_authenticator.as_slice())
            & ct_is_zero(epoch_secrets.external_secret.as_slice())
            & ct_is_zero(epoch_secrets.confirmation_key.as_slice())
            & ct_is_zero(epoch_secrets.membership_key.as_slice())
            & ct_is_zero(epoch_secrets.resumption_psk.as_slice())
            & ct_is_zero(epoch_secrets.init_secret.as_slice());
        if !all_zero {
            return Err(Error::InvalidSnapshot);
        }
    }
    let secret_tree = decode_secret_tree(
        suite,
        secret_tree_raw.ok_or(Error::InvalidSnapshot)?,
        tree.n_leaves(),
        own_leaf,
        limits,
    )?;

    let q_bytes = queue_raw.ok_or(Error::InvalidSnapshot)?;
    let mut qr = Reader::new(q_bytes);
    let own_self_remove = qr.read_option(|sr| {
        let rref = sr.read_opaque()?;
        let leaf = sr.read_u32()?;
        if rref.len() != suite.hash_len() || leaf != own_leaf {
            return Err(Error::InvalidSnapshot);
        }
        Ok((rref, leaf))
    })?;
    // Align queue sub-reader cap with MAX_SNAPSHOT_BYTES (closes PoC H5!)
    let mut psub = qr.read_sub_reader_bounded(MAX_SNAPSHOT_BYTES)?;
    let mut queue = ProposalQueue::new();
    queue.own_self_remove = own_self_remove;
    let mut queue_bytes = 0usize;
    while !psub.is_empty() {
        let reference = psub.read_opaque()?;
        if reference.len() != suite.hash_len() {
            return Err(Error::InvalidSnapshot);
        }
        let sender = Sender::decode(&mut psub)?;
        let proposal = Proposal::decode(&mut psub)?;
        proposal.validate_syntax()?;
        if VERIFY_FULL {
            // Allow already-queued NewMemberProposal entries even if the host later toggled
            // `allow_new_member_proposals = false`; proposal selection cleanly skips them.
            validate_incoming_proposal::<P>(
                suite,
                &group_context,
                &tree,
                sender,
                WireFormat::PublicMessage,
                &proposal,
                None,
                true,
            )?;
        }
        queue.add_with_running_bytes(
            &mut queue_bytes,
            PendingProposal {
                reference,
                sender,
                proposal,
            },
        )?;
    }
    qr.finish()?;

    if let Some(uk_bytes) = pending_update_keys_raw {
        let mut ukr = Reader::new(uk_bytes);
        let mut prev_ref: Option<Vec<u8>> = None;
        while !ukr.is_empty() {
            if queue.pending_update_keys.len() >= MAX_PENDING_PER_SENDER {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
            let rref = ukr.read_opaque()?;
            if rref.len() != suite.hash_len() {
                return Err(Error::InvalidSnapshot);
            }
            if let Some(ref prev) = prev_ref
                && rref <= *prev
            {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
            prev_ref = Some(rref.clone());
            let mut sk_arr = ukr.read_fixed::<32>()?;
            let sk = SecretArray::from_slice(&sk_arr)?;
            sk_arr.zeroize();
            queue.record_own_update_key(rref, sk)?;
        }
    }

    let pe_bytes = past_epochs_raw.ok_or(Error::InvalidSnapshot)?;
    let mut pr = Reader::new(pe_bytes);
    let mut past_epochs = Vec::new();
    let mut prev_pe_epoch: Option<u64> = None;
    while !pr.is_empty() {
        if past_epochs.len() >= max_past_epochs {
            return Err(Error::InvalidSnapshot);
        }
        let epoch = pr.read_u64()?;
        if epoch >= group_context.epoch {
            return Err(Error::InvalidSnapshot);
        }
        if let Some(pe_prev) = prev_pe_epoch
            && epoch <= pe_prev
        {
            return Err(Error::NonCanonicalSnapshotSlot);
        }
        prev_pe_epoch = Some(epoch);
        let n_leaves = pr.read_u32()?;
        if n_leaves == 0
            || n_leaves > tree_math::MAX_LEAVES
            || !n_leaves.is_power_of_two()
            || own_leaf >= n_leaves
        {
            return Err(Error::InvalidSnapshot);
        }
        let gc_start = pr.pos();
        let gc = GroupContext::decode(&mut pr)?;
        let gc_end = pr.pos();
        let gc_bytes: Arc<[u8]> = Arc::from(
            pe_bytes
                .get(gc_start..gc_end)
                .ok_or(Error::InvalidSnapshot)?,
        );
        if gc.epoch != epoch || gc.cipher_suite != suite || gc.group_id != group_context.group_id {
            return Err(Error::InvalidSnapshot);
        }
        validate_extensions(&gc.extensions, ExtensionSite::GroupContext)?;
        let members: Vec<PastEpochMember> = pr.read_vec(n_leaves as usize)?;
        let mut prev_leaf: Option<u32> = None;
        for m in &members {
            if m.leaf_index >= n_leaves || m.signature_key.len() != suite.sig_pk_len() {
                return Err(Error::InvalidSnapshot);
            }
            if let Some(pl) = prev_leaf
                && m.leaf_index <= pl
            {
                return Err(Error::NonCanonicalSnapshotSlot);
            }
            prev_leaf = Some(m.leaf_index);
            if VERIFY_FULL {
                P::validate_sig_key(suite, &m.signature_key)?;
            }
        }
        let sds = pr.read_opaque_slice()?;
        let st_raw = pr.read_opaque_slice_bounded(MAX_SNAPSHOT_BYTES)?;
        let rpsk = pr.read_opaque_slice()?;
        if sds.len() != suite.hash_len() || rpsk.len() != suite.hash_len() {
            return Err(Error::InvalidSnapshot);
        }
        let st = decode_secret_tree(suite, st_raw, n_leaves, own_leaf, limits)?;
        past_epochs.push(PastEpochState {
            epoch,
            n_leaves,
            group_context: Arc::new(gc),
            group_context_bytes: gc_bytes,
            members: Arc::from(members),
            sender_data_secret: SecretBytes::from_slice(sds),
            secret_tree: st,
            resumption_psk: SecretBytes::from_slice(rpsk),
        });
    }

    if evicted
        && (!queue.pending.is_empty()
            || queue.own_self_remove.is_some()
            || !queue.pending_update_keys.is_empty()
            || !past_epochs.is_empty())
    {
        return Err(Error::InvalidSnapshot);
    }

    Ok(Box::new(SnapshotData {
        suite,
        own_leaf,
        revision,
        suspended,
        evicted,
        allow_new_member_proposals,
        limits,
        max_past_epochs,
        group_context,
        interim_transcript_hash,
        tree,
        epoch_secrets,
        secret_tree,
        sig_seed,
        private_keys,
        queue,
        past_epochs,
        suspended_reinit,
        unknown_optional_tlvs,
    }))
}
