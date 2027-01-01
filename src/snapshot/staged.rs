//! Crash-safe MAC-authenticated serialization for `StagedCommit<P>`.
//! Allows host applications to atomically persist a staged commit BEFORE publishing or merging
//! so a process crash between `create_commit`/`process_message` and `merge_staged_commit`
//! NEVER strands the member or triggers `GenerationAlreadyConsumed` on replay.

use crate::codec::{Decode, Encode, Reader, SecretWriter, Writer, opaque_wire_len};
use crate::crypto::CryptoProvider;
use crate::extensions::{ExtensionSite, validate_extensions};
use crate::group::{Group, LeafChange, StagedCommit};
use crate::proposals::{Proposal, ReInitProposal};
use crate::types::{
    Credential, Error, Extension, LeafNode, MAX_EXTENSIONS, MAX_PROPOSALS_PER_COMMIT, MAX_PSKS,
    MAX_TREE_NODES, PreSharedKeyId, Result, SecretBytes, Sender,
};

use super::{
    MAX_SNAPSHOT_BYTES, SNAPSHOT_VERSION, decode_snapshot_boxed_verified_with_aad,
    decode_snapshot_boxed_with_aad, verify_snapshot_mac,
};

pub const STAGED_MAGIC: &[u8; 4] = b"RMSC";
const STAGED_NEXT_GROUP_DOMAIN: &[u8] = b"RMSC-NEXT-GROUP-V2";

fn staged_next_group_aad(
    base_own_leaf: u32,
    base_group_id: &[u8],
    base_epoch: u64,
    base_tree_hash: &[u8],
    base_interim_transcript_hash: &[u8],
    outer_aad: &[u8],
) -> Result<Vec<u8>> {
    let mut w = Writer::with_capacity(
        STAGED_NEXT_GROUP_DOMAIN.len()
            + 4
            + 4
            + base_group_id.len()
            + 8
            + 4
            + base_tree_hash.len()
            + 4
            + base_interim_transcript_hash.len()
            + 8
            + outer_aad.len(),
    );
    w.write_bytes(STAGED_NEXT_GROUP_DOMAIN);
    w.write_u32(base_own_leaf);
    w.write_opaque(base_group_id)?;
    w.write_u64(base_epoch);
    w.write_opaque(base_tree_hash)?;
    w.write_opaque(base_interim_transcript_hash)?;
    w.write_u64(outer_aad.len() as u64);
    w.write_bytes(outer_aad);
    Ok(w.into_bytes())
}

impl<P: CryptoProvider> StagedCommit<P> {
    /// Serialize this `StagedCommit` into a MAC-authenticated `SecretBytes` blob bound to
    /// `storage_mac_key` and caller-supplied `aad` so it can be persisted crash-safely before
    /// `merge_staged_commit`. Allocates exact final capacity (zero secret buffer reallocations).
    ///
    /// # Security
    /// `storage_mac_key` + `aad` provides **authenticity/integrity ONLY — NOT encryption at rest**.
    /// The embedded `next_group` snapshot contains plaintext secret keys; hosts MUST encrypt
    /// exported blobs with at-rest AEAD before writing to untrusted storage.
    pub fn export(&self, storage_mac_key: &[u8; 32], aad: &[u8]) -> Result<SecretBytes> {
        let inner_aad = staged_next_group_aad(
            self.base_own_leaf,
            &self.base_group_id,
            self.base_epoch,
            &self.base_tree_hash,
            &self.base_interim_transcript_hash,
            aad,
        )?;
        let next_snap: Option<SecretBytes> = match &self.next_group {
            Some(g) => Some(g.snapshot_with_aad(storage_mac_key, &inner_aad)?),
            None => None,
        };
        // Pre-encode all public metadata first so the secret-bearing `SecretWriter` is sized
        // to the exact final byte length (zero heap reallocations on secret bytes!).
        let mut pub_w = Writer::new();
        pub_w.write_bytes(STAGED_MAGIC);
        pub_w.write_u16(SNAPSHOT_VERSION);
        self.sender.encode(&mut pub_w)?;
        pub_w.write_u8(u8::from(self.is_external));
        pub_w.write_opaque(&self.authenticated_data)?;
        pub_w.write_option(&self.committer_credential, |c, w2| c.encode(w2))?;
        pub_w.write_option(&self.committer_signature_key, |k, w2| w2.write_opaque(k))?;
        pub_w.write_option(&self.commit_message, |m, w2| w2.write_opaque(m))?;
        pub_w.write_option(&self.welcome, |m, w2| w2.write_opaque(m))?;
        pub_w.write_option(&self.group_info, |m, w2| w2.write_opaque(m))?;
        pub_w.write_u32_vec(&self.added_leaves)?;
        pub_w.write_u32_vec(&self.removed_leaves)?;
        pub_w.write_u32_vec(&self.updated_leaves)?;
        pub_w.write_sub(|lw| {
            for lc in &self.leaf_changes {
                lw.write_u32(lc.leaf_index);
                lw.write_option(&lc.old_leaf, |l, w2| l.encode(w2))?;
                lw.write_option(&lc.new_leaf, |l, w2| l.encode(w2))?;
            }
            Ok(())
        })?;
        pub_w.write_sub(|sw2| {
            for r in &self.skipped_proposal_refs {
                sw2.write_opaque(r)?;
            }
            Ok(())
        })?;
        pub_w.write_vec(&self.new_extensions)?;
        pub_w.write_vec(&self.psks)?;
        pub_w.write_sub(|ew| {
            for (cid, data) in &self.ephemerals {
                ew.write_u16(*cid);
                ew.write_opaque(data)?;
            }
            Ok(())
        })?;
        pub_w.write_option(&self.reinit, |ri, w2| ri.encode(w2))?;
        pub_w.write_u32(self.base_own_leaf);
        pub_w.write_opaque(&self.base_group_id)?;
        pub_w.write_u64(self.base_epoch);
        pub_w.write_opaque(&self.base_tree_hash)?;
        pub_w.write_opaque(&self.base_interim_transcript_hash)?;
        let pub_prefix = pub_w.into_bytes();

        let next_field_len = 1 + next_snap.as_ref().map_or(0, |s| opaque_wire_len(s.len()));
        let payload_len = pub_prefix
            .len()
            .checked_add(next_field_len)
            .ok_or(Error::LimitExceeded)?;
        let final_len = payload_len.checked_add(32).ok_or(Error::LimitExceeded)?;
        if final_len > MAX_SNAPSHOT_BYTES {
            return Err(Error::LimitExceeded);
        }

        let mut sw = SecretWriter::with_capacity(final_len);
        {
            let w = sw.writer();
            w.write_bytes(&pub_prefix);
            w.write_option(&next_snap, |snap, w2| w2.write_opaque(snap.as_slice()))?;
        }
        debug_assert_eq!(sw.len(), payload_len);
        debug_assert_eq!(sw.capacity(), final_len);

        let aad_len = (aad.len() as u64).to_be_bytes();
        let mac = P::hmac_sha256_chunks(storage_mac_key, &[sw.as_slice(), &aad_len, aad])?;
        sw.writer().write_bytes(&mac);
        debug_assert_eq!(sw.len(), final_len);
        debug_assert_eq!(sw.capacity(), final_len);
        Ok(sw.into_secret_bytes())
    }

    /// Restore a previously exported `StagedCommit` after a crash/restart, verifying MAC, `aad`,
    /// domain-separated inner `next_group` MAC, and outer/inner cross-field consistency.
    pub fn import(
        bytes: &[u8],
        storage_mac_key: &[u8; 32],
        aad: &[u8],
        padding_size: usize,
    ) -> Result<Self> {
        Self::import_inner::<false>(bytes, storage_mac_key, aad, padding_size)
    }

    /// Like `import`, additionally running full `O(N)` verified snapshot validation on the
    /// embedded `next_group` (signatures, parent hashes, PQ keypair derivations, and extensions).
    pub fn import_verified(
        bytes: &[u8],
        storage_mac_key: &[u8; 32],
        aad: &[u8],
        padding_size: usize,
    ) -> Result<Self> {
        Self::import_inner::<true>(bytes, storage_mac_key, aad, padding_size)
    }

    fn import_inner<const VERIFY_FULL: bool>(
        bytes: &[u8],
        storage_mac_key: &[u8; 32],
        aad: &[u8],
        padding_size: usize,
    ) -> Result<Self> {
        if bytes.len() < 32 + 6 || bytes.len() > MAX_SNAPSHOT_BYTES {
            return Err(Error::InvalidSnapshot);
        }
        let (payload, mac) = bytes.split_at(bytes.len() - 32);
        verify_snapshot_mac::<P>(payload, mac, storage_mac_key, aad)?;

        let mut r = Reader::new(payload);
        if &r.read_fixed::<4>()? != STAGED_MAGIC || r.read_u16()? != SNAPSHOT_VERSION {
            return Err(Error::InvalidSnapshot);
        }
        let sender = Sender::decode(&mut r)?;
        let is_external = match r.read_u8()? {
            0 => false,
            1 => true,
            _ => return Err(Error::InvalidSnapshot),
        };
        if (is_external && !matches!(sender, Sender::NewMemberCommit))
            || (!is_external && !matches!(sender, Sender::Member(_)))
        {
            return Err(Error::InvalidSnapshot);
        }
        let authenticated_data = r.read_opaque()?;
        let committer_credential = r.read_option(Credential::decode)?;
        let committer_signature_key = r.read_option(|sr| sr.read_opaque())?;
        let commit_message = r.read_option(|sr| sr.read_opaque_bounded(MAX_SNAPSHOT_BYTES))?;
        let welcome = r.read_option(|sr| sr.read_opaque_bounded(MAX_SNAPSHOT_BYTES))?;
        let group_info = r.read_option(|sr| sr.read_opaque_bounded(MAX_SNAPSHOT_BYTES))?;
        let added_leaves = r.read_u32_vec(MAX_TREE_NODES)?;
        let removed_leaves = r.read_u32_vec(MAX_TREE_NODES)?;
        let updated_leaves = r.read_u32_vec(MAX_TREE_NODES)?;
        let mut lc_sub = r.read_sub_reader_bounded(MAX_SNAPSHOT_BYTES)?;
        let mut leaf_changes = Vec::new();
        while !lc_sub.is_empty() {
            if leaf_changes.len() >= MAX_TREE_NODES {
                return Err(Error::LimitExceeded);
            }
            leaf_changes.push(LeafChange {
                leaf_index: lc_sub.read_u32()?,
                old_leaf: lc_sub.read_option(LeafNode::decode)?,
                new_leaf: lc_sub.read_option(LeafNode::decode)?,
            });
        }
        let mut skip_sub = r.read_sub_reader_bounded(MAX_SNAPSHOT_BYTES)?;
        let mut skipped_proposal_refs = Vec::new();
        while !skip_sub.is_empty() {
            if skipped_proposal_refs.len() >= MAX_PROPOSALS_PER_COMMIT {
                return Err(Error::LimitExceeded);
            }
            skipped_proposal_refs.push(skip_sub.read_opaque()?);
        }
        let mut ext_sub = r.read_sub_reader_bounded(MAX_SNAPSHOT_BYTES)?;
        let mut new_extensions = Vec::new();
        while !ext_sub.is_empty() {
            if new_extensions.len() >= MAX_EXTENSIONS {
                return Err(Error::LimitExceeded);
            }
            new_extensions.push(Extension::decode(&mut ext_sub)?);
        }
        validate_extensions(&new_extensions, ExtensionSite::GroupContext)?;
        let mut psk_sub = r.read_sub_reader_bounded(MAX_SNAPSHOT_BYTES)?;
        let mut psks = Vec::new();
        while !psk_sub.is_empty() {
            if psks.len() >= MAX_PSKS {
                return Err(Error::LimitExceeded);
            }
            psks.push(PreSharedKeyId::decode(&mut psk_sub)?);
        }
        let mut eph_sub = r.read_sub_reader_bounded(MAX_SNAPSHOT_BYTES)?;
        let mut ephemerals = Vec::new();
        while !eph_sub.is_empty() {
            if ephemerals.len() >= MAX_PROPOSALS_PER_COMMIT {
                return Err(Error::LimitExceeded);
            }
            ephemerals.push((
                eph_sub.read_u16()?,
                eph_sub.read_opaque_bounded(MAX_SNAPSHOT_BYTES)?,
            ));
        }
        let reinit = r.read_option(ReInitProposal::decode)?;
        let base_own_leaf = r.read_u32()?;
        let base_group_id = r.read_opaque()?;
        if base_group_id.is_empty() {
            return Err(Error::InvalidSnapshot);
        }
        if let Some(ref ri) = reinit {
            Proposal::ReInit(ri.clone()).validate_syntax()?;
            if ri.group_id == base_group_id {
                return Err(Error::InvalidSnapshot);
            }
        }
        let base_epoch = r.read_u64()?;
        let base_tree_hash = r.read_opaque()?;
        let base_interim_transcript_hash = r.read_opaque()?;
        let inner_aad = staged_next_group_aad(
            base_own_leaf,
            &base_group_id,
            base_epoch,
            &base_tree_hash,
            &base_interim_transcript_hash,
            aad,
        )?;
        let next_group = r.read_option(|sr| {
            let snap_bytes = sr.read_opaque_slice_bounded(MAX_SNAPSHOT_BYTES)?;
            let d = if VERIFY_FULL {
                decode_snapshot_boxed_verified_with_aad::<P>(
                    snap_bytes,
                    storage_mac_key,
                    &inner_aad,
                    Some(&base_group_id),
                    0,
                )?
            } else {
                decode_snapshot_boxed_with_aad::<P>(
                    snap_bytes,
                    storage_mac_key,
                    &inner_aad,
                    Some(&base_group_id),
                    0,
                )?
            };
            Ok(Box::new(Group::from_snapshot_data(d, padding_size)))
        })?;
        r.finish()?;

        // Cross-field & next-epoch consistency validation (F-15)
        if let Some(ref ng) = next_group {
            let exp_epoch = base_epoch.checked_add(1).ok_or(Error::InvalidSnapshot)?;
            let nh = ng.suite().hash_len();
            if ng.epoch() != exp_epoch
                || ng.is_evicted()
                || ng.own_leaf() != base_own_leaf
                || ng.is_suspended() != reinit.is_some()
                || ng.suspended_reinit() != reinit.as_ref()
                || ng.group_context().extensions != new_extensions
                || !ng.pending_proposals().is_empty()
                || !ng.past_epochs.is_empty()
                || ng.queue.own_self_remove.is_some()
                || !ng.queue.pending_update_keys.is_empty()
                || base_tree_hash.len() != nh
                || base_interim_transcript_hash.len() != nh
            {
                return Err(Error::InvalidSnapshot);
            }
        }

        Ok(Self {
            sender,
            is_external,
            authenticated_data,
            committer_credential,
            committer_signature_key,
            commit_message,
            welcome,
            group_info,
            added_leaves,
            removed_leaves,
            updated_leaves,
            leaf_changes,
            skipped_proposal_refs,
            new_extensions,
            psks,
            ephemerals,
            reinit,
            base_own_leaf,
            base_group_id,
            base_epoch,
            base_tree_hash,
            base_interim_transcript_hash,
            next_group,
        })
    }
}
