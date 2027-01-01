//! Single canonical versioned binary `Snapshot` v2 with MAC authentication + external AAD binding,
//! compact past-epoch state (for mobile <24 MiB NSE budgets), explicit `0x8000` critical vs
//! optional TLV tag handling, monotonic revision binding, and single-pass exact-pre-sized
//! `SecretWriter` zero-reallocation encoding.

mod decode;
mod secrets;
pub mod staged;

use std::sync::Arc;

use crate::codec::{Decode, Encode, Reader, SecretWriter, Writer, opaque_wire_len, varint_len};
use crate::crypto::{CryptoProvider, ct_eq};
use crate::key_schedule::ActiveEpochSecrets;
use crate::proposals::{MAX_PENDING_PER_SENDER, ProposalQueue, ReInitProposal};
use crate::secret_tree::{RatchetLimits, SecretTree};
use crate::tree::{PrivateTreeKeys, RatchetTree};
use crate::types::{
    CipherSuite, Credential, Error, GroupContext, MAX_EXTENSIONS, Result, SecretArray, SecretBytes,
};

use decode::decode_snapshot_inner;
use secrets::{
    active_epoch_secrets_wire_len, encode_active_epoch_secrets_into, encode_secret_tree_into,
    secret_tree_wire_len,
};

pub const SNAPSHOT_MAGIC: &[u8; 4] = b"RMLS";
pub const SNAPSHOT_VERSION: u16 = 2;
pub const TLV_CRITICAL_BIT: u16 = 0x8000;
/// Explicit 64 MiB upper bound for snapshots (handles 4096 PQ leaves + past epochs).
pub const MAX_SNAPSHOT_BYTES: usize = 64 * 1024 * 1024;
/// Maximum allowed `RatchetLimits::max_skipped_keys` (enforced on create, encode, and decode).
pub const MAX_SKIPPED_KEYS_LIMIT: usize = 256;
/// Maximum allowed `GroupConfig::max_past_epochs` (enforced on create, encode, and decode).
pub const MAX_PAST_EPOCHS_LIMIT: usize = 64;
/// Maximum allowed forward ratchet gap (enforced on create, encode, and decode).
pub const MAX_FORWARD_GAP_LIMIT: u32 = 100_000;
/// Maximum private tree keys along a leaf's direct path (`log2(4096) + 1 = 13`, cap 14).
pub(crate) const MAX_PRIVATE_TREE_KEYS: usize = 14;

pub(crate) const META_FLAG_SUSPENDED: u8 = 1 << 0;
pub(crate) const META_FLAG_EVICTED: u8 = 1 << 1;
pub(crate) const META_FLAG_ALLOW_NEW_MEMBER_PROPOSALS: u8 = 1 << 2;
pub(crate) const META_FLAGS_MASK: u8 =
    META_FLAG_SUSPENDED | META_FLAG_EVICTED | META_FLAG_ALLOW_NEW_MEMBER_PROPOSALS;

pub(crate) const TAG_META: u16 = 0x8001;
pub(crate) const TAG_GROUP_CONTEXT: u16 = 0x8002;
pub(crate) const TAG_INTERIM_TRANSCRIPT: u16 = 0x8003;
pub(crate) const TAG_RATCHET_TREE: u16 = 0x8004;
pub(crate) const TAG_EPOCH_SECRETS: u16 = 0x8005;
pub(crate) const TAG_SECRET_TREE: u16 = 0x8006;
pub(crate) const TAG_SIG_SEED: u16 = 0x8007;
pub(crate) const TAG_PRIVATE_TREE_KEYS: u16 = 0x8008;
pub(crate) const TAG_PROPOSAL_QUEUE: u16 = 0x8009;
pub(crate) const TAG_PAST_EPOCHS: u16 = 0x800a;
pub(crate) const TAG_SUSPENDED_REINIT: u16 = 0x800b;
pub(crate) const TAG_PENDING_UPDATE_KEYS: u16 = 0x800c;

/// Minimal per-member entry retained in `PastEpochState` for delayed application signature
/// verification and RFC 9420 §11.3 Branch membership validation (5× smaller than full RatchetTree).
#[derive(Clone, PartialEq, Eq)]
pub struct PastEpochMember {
    pub leaf_index: u32,
    pub signature_key: Vec<u8>,
    pub credential: Credential,
}

impl core::fmt::Debug for PastEpochMember {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PastEpochMember")
            .field("leaf_index", &self.leaf_index)
            .field("signature_key", &crate::codec::RedactedBytes(self.signature_key.len()))
            .field("credential", &self.credential)
            .finish()
    }
}

impl Encode for PastEpochMember {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u32(self.leaf_index);
        w.write_opaque(&self.signature_key)?;
        self.credential.encode(w)
    }
}

impl Decode for PastEpochMember {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            leaf_index: r.read_u32()?,
            signature_key: r.read_opaque()?,
            credential: Credential::decode(r)?,
        })
    }
}

/// Compact retained past-epoch state for delayed application message decryption & Branch PSKs.
#[derive(Clone)]
pub struct PastEpochState {
    pub epoch: u64,
    pub n_leaves: u32,
    pub group_context: Arc<GroupContext>,
    pub group_context_bytes: Arc<[u8]>,
    /// Sorted strictly ascending by `leaf_index` for `O(log N)` lookup.
    pub members: Arc<[PastEpochMember]>,
    pub sender_data_secret: SecretBytes,
    pub secret_tree: SecretTree,
    pub resumption_psk: SecretBytes,
}

impl PastEpochState {
    /// Look up a past-epoch member's signature public key in `O(log N)` time.
    pub fn member_sig_key(&self, leaf_index: u32) -> Option<&[u8]> {
        self.members
            .binary_search_by_key(&leaf_index, |m| m.leaf_index)
            .ok()
            .map(|i| self.members[i].signature_key.as_slice())
    }
}

/// Zero-copy borrowed view used for single-pass exact-pre-sized Snapshot v2 serialization.
pub struct SnapshotView<'a> {
    pub suite: CipherSuite,
    pub own_leaf: u32,
    pub revision: u64,
    pub suspended: bool,
    pub evicted: bool,
    pub allow_new_member_proposals: bool,
    pub limits: RatchetLimits,
    pub max_past_epochs: usize,
    pub group_context: &'a GroupContext,
    pub interim_transcript_hash: &'a [u8],
    pub tree: &'a RatchetTree,
    pub epoch_secrets: &'a ActiveEpochSecrets,
    pub secret_tree: &'a SecretTree,
    pub sig_seed: &'a SecretArray<32>,
    pub private_keys: &'a PrivateTreeKeys,
    pub queue: &'a ProposalQueue,
    pub past_epochs: &'a [PastEpochState],
    pub suspended_reinit: Option<&'a ReInitProposal>,
    pub unknown_optional_tlvs: &'a [(u16, Vec<u8>)],
}

/// Complete decoded state of an `rmls` `Group`.
#[derive(Clone)]
pub struct SnapshotData {
    pub suite: CipherSuite,
    pub own_leaf: u32,
    pub revision: u64,
    pub suspended: bool,
    pub evicted: bool,
    pub allow_new_member_proposals: bool,
    pub limits: RatchetLimits,
    pub max_past_epochs: usize,
    pub group_context: GroupContext,
    pub interim_transcript_hash: Vec<u8>,
    pub tree: RatchetTree,
    pub epoch_secrets: ActiveEpochSecrets,
    pub secret_tree: SecretTree,
    pub sig_seed: SecretArray<32>,
    pub private_keys: PrivateTreeKeys,
    pub queue: ProposalQueue,
    pub past_epochs: Vec<PastEpochState>,
    pub suspended_reinit: Option<ReInitProposal>,
    /// Unknown optional (`tag & 0x8000 == 0`) TLVs preserved verbatim in strictly ascending tag order.
    pub unknown_optional_tlvs: Vec<(u16, Vec<u8>)>,
}

impl SnapshotData {
    pub fn as_view(&self) -> SnapshotView<'_> {
        SnapshotView {
            suite: self.suite,
            own_leaf: self.own_leaf,
            revision: self.revision,
            suspended: self.suspended,
            evicted: self.evicted,
            allow_new_member_proposals: self.allow_new_member_proposals,
            limits: self.limits,
            max_past_epochs: self.max_past_epochs,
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
        }
    }
}

#[inline]
fn tlv_wire_len(val_len: usize) -> usize {
    2 + opaque_wire_len(val_len)
}

fn write_tlv_bytes(w: &mut Writer, tag: u16, data: &[u8]) -> Result<()> {
    w.write_u16(tag);
    w.write_opaque(data)
}

/// Verify domain-separated Snapshot MAC over `payload || (aad.len() as u64).to_be_bytes() || aad`
/// using zero-allocation streaming HMAC-SHA256 (eliminates copying multi-MiB snapshots on restore!).
pub(crate) fn verify_snapshot_mac<P: CryptoProvider>(
    payload: &[u8],
    mac: &[u8],
    storage_mac_key: &[u8; 32],
    aad: &[u8],
) -> Result<()> {
    let aad_len = (aad.len() as u64).to_be_bytes();
    let expected = P::hmac_sha256_chunks(storage_mac_key, &[payload, &aad_len, aad])?;
    if !ct_eq(&expected, mac) {
        return Err(Error::InvalidMac);
    }
    Ok(())
}

#[cfg(kani)]
pub(crate) fn verify_snapshot_mac_for_kani<P: CryptoProvider>(
    payload: &[u8],
    mac: &[u8],
    storage_mac_key: &[u8; 32],
    aad: &[u8],
) -> Result<()> {
    verify_snapshot_mac::<P>(payload, mac, storage_mac_key, aad)
}

#[cfg(kani)]
pub(crate) fn decode_active_epoch_secrets_for_kani(
    suite: CipherSuite,
    bytes: &[u8],
) -> Result<ActiveEpochSecrets> {
    secrets::decode_active_epoch_secrets(suite, bytes)
}

#[cfg(kani)]
pub(crate) fn parse_snapshot_header_for_kani<'a>(
    payload: &'a [u8],
    expected_group_id: Option<&[u8]>,
    min_revision: u64,
) -> Result<(CipherSuite, &'a [u8], u64, u64, &'a [u8])> {
    let hdr = decode::parse_snapshot_header(payload, expected_group_id, min_revision)?;
    Ok((hdr.suite, hdr.group_id, hdr.epoch, hdr.revision, hdr.tlv_bytes))
}

#[cfg(kani)]
pub(crate) fn parse_snapshot_tlv_frame_for_kani(tlv_bytes: &[u8]) -> Result<Vec<(u16, &[u8])>> {
    decode::parse_snapshot_tlv_frame(tlv_bytes)
}

#[cfg(kani)]
pub(crate) fn parse_snapshot_meta_for_kani(
    val: &[u8],
) -> Result<(u32, bool, bool, bool, RatchetLimits, usize)> {
    decode::parse_snapshot_meta(val)
}

/// Encode `SnapshotData` into Snapshot v2 `SecretBytes` with empty external AAD.
///
/// # Security
/// `storage_mac_key` provides **authenticity and anti-rollback integrity ONLY — NOT encryption
/// at rest**. Encrypt the returned `SecretBytes` with at-rest AEAD before persisting.
pub fn encode_snapshot<P: CryptoProvider>(
    data: &SnapshotData,
    storage_mac_key: &[u8; 32],
) -> Result<SecretBytes> {
    encode_snapshot_view_with_aad::<P>(&data.as_view(), storage_mac_key, &[])
}

/// Single-pass zero-reallocation Snapshot v2 encoder with external `aad` MAC binding.
/// Pre-encodes ONLY public non-secret sections, computes the exact total byte length, and writes
/// every secret-bearing field directly into ONE exact-pre-sized `SecretWriter`.
///
/// # Security
/// `storage_mac_key` + `aad` provides **authenticity and anti-rollback integrity ONLY — NOT
/// confidentiality/encryption at rest**. The returned `SecretBytes` contain plaintext secret keys;
/// hosts MUST encrypt snapshots with at-rest AEAD before writing to untrusted storage.
pub fn encode_snapshot_view_with_aad<P: CryptoProvider>(
    view: &SnapshotView<'_>,
    storage_mac_key: &[u8; 32],
    aad: &[u8],
) -> Result<SecretBytes> {
    if view.limits.max_skipped_keys > MAX_SKIPPED_KEYS_LIMIT
        || view.max_past_epochs > MAX_PAST_EPOCHS_LIMIT
        || view.limits.max_forward_app > MAX_FORWARD_GAP_LIMIT
        || view.limits.max_forward_handshake > MAX_FORWARD_GAP_LIMIT
        || view.queue.pending_update_keys.len() > MAX_PENDING_PER_SENDER
    {
        return Err(Error::LimitExceeded);
    }
    let max_skipped_u32 =
        u32::try_from(view.limits.max_skipped_keys).map_err(|_| Error::LengthOverflow)?;
    let max_past_u32 = u32::try_from(view.max_past_epochs).map_err(|_| Error::LengthOverflow)?;

    // 1. Pre-encode ONLY public non-secret sections to compute exact zero-reallocation byte lengths
    let gc_bytes = view.group_context.to_bytes()?;
    let tree_bytes = view.tree.encode_wire()?;
    let reinit_bytes = view
        .suspended_reinit
        .map(Encode::to_bytes)
        .transpose()?;

    let mut q_w = Writer::new();
    q_w.write_option(&view.queue.own_self_remove, |(sr_ref, leaf), w2| {
        w2.write_opaque(sr_ref)?;
        w2.write_u32(*leaf);
        Ok(())
    })?;
    q_w.write_sub(|pw| {
        for p in &view.queue.pending {
            pw.write_opaque(&p.reference)?;
            p.sender.encode(pw)?;
            p.proposal.encode(pw)?;
        }
        Ok(())
    })?;
    let queue_bytes = q_w.into_bytes();

    // Pre-encode public parts of past epochs (reuses cached group_context_bytes + compact sorted member table)
    let mut pe_public: Vec<(&[u8], Vec<u8>, usize)> = Vec::with_capacity(view.past_epochs.len());
    let mut pe_body_len = 0usize;
    for pe in view.past_epochs {
        let pe_gc = pe.group_context_bytes.as_ref();
        let mut mw = Writer::new();
        mw.write_vec(&pe.members)?;
        let pe_members = mw.into_bytes();
        let pe_st_len = secret_tree_wire_len(&pe.secret_tree);
        pe_body_len = pe_body_len
            .checked_add(
                8 + 4
                    + pe_gc.len()
                    + pe_members.len()
                    + opaque_wire_len(pe.sender_data_secret.len())
                    + opaque_wire_len(pe_st_len)
                    + opaque_wire_len(pe.resumption_psk.len()),
            )
            .ok_or(Error::LengthOverflow)?;
        pe_public.push((pe_gc, pe_members, pe_st_len));
    }

    // Sort & validate pending_update_keys canonically (strictly ascending unique ProposalRef)
    let mut sorted_uk: Vec<(&[u8], &[u8])> = view
        .queue
        .pending_update_keys
        .iter()
        .map(|(r, sk)| (r.as_slice(), sk.as_slice()))
        .collect();
    sorted_uk.sort_by(|a, b| a.0.cmp(b.0));
    for i in 1..sorted_uk.len() {
        if sorted_uk[i].0 == sorted_uk[i - 1].0 {
            return Err(Error::NonCanonicalSnapshotSlot);
        }
    }
    let uk_body_len: usize = sorted_uk
        .iter()
        .map(|(r, _)| opaque_wire_len(r.len()) + 32)
        .sum();

    // Validate & sort unknown_optional_tlvs (reject 0x0000, critical bit, duplicates)
    let mut sorted_opt: Vec<(u16, &[u8])> = view
        .unknown_optional_tlvs
        .iter()
        .map(|(t, v)| (*t, v.as_slice()))
        .collect();
    sorted_opt.sort_by_key(|(t, _)| *t);
    let mut prev_opt: Option<u16> = None;
    for &(tag, _) in &sorted_opt {
        if tag == 0 {
            return Err(Error::ZeroIdNotAllowed);
        }
        if (tag & TLV_CRITICAL_BIT) != 0 {
            return Err(Error::UnknownCriticalTlv(tag));
        }
        if let Some(p) = prev_opt
            && tag <= p
        {
            return Err(Error::DuplicateExtension);
        }
        prev_opt = Some(tag);
    }

    let meta_body_len = 4 + 1 + 4 + 4 + 4 + 4;
    let es_body_len = active_epoch_secrets_wire_len(view.epoch_secrets);
    let st_body_len = secret_tree_wire_len(view.secret_tree);
    let pk_body_len = view.private_keys.keys.len() * 36;

    let mut tlv_count = 10usize;
    let mut tlv_body_len = tlv_wire_len(meta_body_len)
        + tlv_wire_len(gc_bytes.len())
        + tlv_wire_len(view.interim_transcript_hash.len())
        + tlv_wire_len(tree_bytes.len())
        + tlv_wire_len(es_body_len)
        + tlv_wire_len(st_body_len)
        + tlv_wire_len(32)
        + tlv_wire_len(pk_body_len)
        + tlv_wire_len(queue_bytes.len())
        + tlv_wire_len(pe_body_len);
    if let Some(ref rb) = reinit_bytes {
        tlv_body_len += tlv_wire_len(rb.len());
        tlv_count += 1;
    }
    if !sorted_uk.is_empty() {
        tlv_body_len += tlv_wire_len(uk_body_len);
        tlv_count += 1;
    }
    for &(_, val) in &sorted_opt {
        tlv_body_len += tlv_wire_len(val.len());
        tlv_count += 1;
    }
    if tlv_count > MAX_EXTENSIONS {
        return Err(Error::LimitExceeded);
    }

    let header_len = 4 + 2 + 2 + opaque_wire_len(view.group_context.group_id.len()) + 8 + 8;
    let payload_len = header_len + varint_len(tlv_body_len) + tlv_body_len;
    let final_len = payload_len + 32;
    if final_len > MAX_SNAPSHOT_BYTES {
        return Err(Error::LimitExceeded);
    }
    // Allocate ONE exact-capacity SecretWriter (zero heap reallocations!)
    let mut sw = SecretWriter::with_capacity(final_len);
    {
        let w = sw.writer();
        w.write_bytes(SNAPSHOT_MAGIC);
        w.write_u16(SNAPSHOT_VERSION);
        view.suite.encode(w)?;
        w.write_opaque(&view.group_context.group_id)?;
        w.write_u64(view.group_context.epoch);
        w.write_u64(view.revision);

        // Write TLV container length prefix and stream every TLV directly into `sw` (zero temp secret buffers!)
        w.write_varint(tlv_body_len)?;

        // 0x8001 TAG_META
        w.write_u16(TAG_META);
        w.write_varint(meta_body_len)?;
        w.write_u32(view.own_leaf);
        let mut flags = 0u8;
        if view.suspended {
            flags |= META_FLAG_SUSPENDED;
        }
        if view.evicted {
            flags |= META_FLAG_EVICTED;
        }
        if view.allow_new_member_proposals {
            flags |= META_FLAG_ALLOW_NEW_MEMBER_PROPOSALS;
        }
        w.write_u8(flags);
        w.write_u32(view.limits.max_forward_app);
        w.write_u32(view.limits.max_forward_handshake);
        w.write_u32(max_skipped_u32);
        w.write_u32(max_past_u32);

        // 0x8002..0x8004
        write_tlv_bytes(w, TAG_GROUP_CONTEXT, &gc_bytes)?;
        write_tlv_bytes(w, TAG_INTERIM_TRANSCRIPT, view.interim_transcript_hash)?;
        write_tlv_bytes(w, TAG_RATCHET_TREE, &tree_bytes)?;

        // 0x8005 TAG_EPOCH_SECRETS (direct into SecretWriter)
        w.write_u16(TAG_EPOCH_SECRETS);
        w.write_varint(es_body_len)?;
        encode_active_epoch_secrets_into(w, view.epoch_secrets)?;

        // 0x8006 TAG_SECRET_TREE (direct into SecretWriter)
        w.write_u16(TAG_SECRET_TREE);
        w.write_varint(st_body_len)?;
        encode_secret_tree_into(w, view.secret_tree)?;

        // 0x8007 TAG_SIG_SEED
        write_tlv_bytes(w, TAG_SIG_SEED, view.sig_seed.as_slice())?;

        // 0x8008 TAG_PRIVATE_TREE_KEYS (direct into SecretWriter)
        w.write_u16(TAG_PRIVATE_TREE_KEYS);
        w.write_varint(pk_body_len)?;
        for (node, sk) in &view.private_keys.keys {
            w.write_u32(*node);
            w.write_bytes(sk.as_slice());
        }

        // 0x8009 TAG_PROPOSAL_QUEUE
        write_tlv_bytes(w, TAG_PROPOSAL_QUEUE, &queue_bytes)?;

        // 0x800a TAG_PAST_EPOCHS (direct into SecretWriter)
        w.write_u16(TAG_PAST_EPOCHS);
        w.write_varint(pe_body_len)?;
        for (pe, (pe_gc, pe_members, pe_st_len)) in view.past_epochs.iter().zip(&pe_public) {
            w.write_u64(pe.epoch);
            w.write_u32(pe.n_leaves);
            w.write_bytes(pe_gc);
            w.write_bytes(pe_members);
            w.write_opaque(pe.sender_data_secret.as_slice())?;
            w.write_varint(*pe_st_len)?;
            encode_secret_tree_into(w, &pe.secret_tree)?;
            w.write_opaque(pe.resumption_psk.as_slice())?;
        }

        // 0x800b TAG_SUSPENDED_REINIT
        if let Some(ref rb) = reinit_bytes {
            write_tlv_bytes(w, TAG_SUSPENDED_REINIT, rb)?;
        }

        // 0x800c TAG_PENDING_UPDATE_KEYS (direct into SecretWriter, canonically sorted)
        if !sorted_uk.is_empty() {
            w.write_u16(TAG_PENDING_UPDATE_KEYS);
            w.write_varint(uk_body_len)?;
            for (r, sk) in &sorted_uk {
                w.write_opaque(r)?;
                w.write_bytes(sk);
            }
        }

        // Optional TLVs
        for &(tag, val) in &sorted_opt {
            write_tlv_bytes(w, tag, val)?;
        }
    }

    debug_assert_eq!(sw.len(), payload_len);
    debug_assert_eq!(sw.capacity(), final_len);

    // Streaming zero-copy domain-separated MAC over payload || aad_len || aad!
    let aad_len = (aad.len() as u64).to_be_bytes();
    let mac = P::hmac_sha256_chunks(storage_mac_key, &[sw.as_slice(), &aad_len, aad])?;
    sw.writer().write_bytes(&mac);
    debug_assert_eq!(sw.len(), final_len);
    debug_assert_eq!(sw.capacity(), final_len);
    Ok(sw.into_secret_bytes())
}

/// Decode a trusted HMAC-authenticated Snapshot v2 (empty external AAD).
pub fn decode_snapshot<P: CryptoProvider>(
    bytes: &[u8],
    storage_mac_key: &[u8; 32],
    expected_group_id: Option<&[u8]>,
    min_revision: u64,
) -> Result<SnapshotData> {
    decode_snapshot_with_aad::<P>(bytes, storage_mac_key, &[], expected_group_id, min_revision)
}

pub(crate) fn decode_snapshot_boxed_with_aad<P: CryptoProvider>(
    bytes: &[u8],
    storage_mac_key: &[u8; 32],
    aad: &[u8],
    expected_group_id: Option<&[u8]>,
    min_revision: u64,
) -> Result<Box<SnapshotData>> {
    decode_snapshot_inner::<P, false>(bytes, storage_mac_key, aad, expected_group_id, min_revision)
}

pub(crate) fn decode_snapshot_boxed_verified_with_aad<P: CryptoProvider>(
    bytes: &[u8],
    storage_mac_key: &[u8; 32],
    aad: &[u8],
    expected_group_id: Option<&[u8]>,
    min_revision: u64,
) -> Result<Box<SnapshotData>> {
    decode_snapshot_inner::<P, true>(bytes, storage_mac_key, aad, expected_group_id, min_revision)
}

/// Decode a trusted HMAC-authenticated Snapshot v2 bound to external `aad`.
/// Skips `O(N)` peer leaf-signature verification and redundant PQ keygens (the HMAC key is
/// the integrity trust boundary).
pub fn decode_snapshot_with_aad<P: CryptoProvider>(
    bytes: &[u8],
    storage_mac_key: &[u8; 32],
    aad: &[u8],
    expected_group_id: Option<&[u8]>,
    min_revision: u64,
) -> Result<SnapshotData> {
    decode_snapshot_inner::<P, false>(bytes, storage_mac_key, aad, expected_group_id, min_revision)
        .map(|b| *b)
}

/// Decode and strictly re-verify a Snapshot v2 (empty external AAD).
pub fn decode_snapshot_verified<P: CryptoProvider>(
    bytes: &[u8],
    storage_mac_key: &[u8; 32],
    expected_group_id: Option<&[u8]>,
    min_revision: u64,
) -> Result<SnapshotData> {
    decode_snapshot_verified_with_aad::<P>(
        bytes,
        storage_mac_key,
        &[],
        expected_group_id,
        min_revision,
    )
}

/// Decode and strictly re-verify a Snapshot v2 bound to external `aad`, including full `O(N)`
/// tree signature/parent-hash validation, PQ keypair derivation checks, transcript length check,
/// own-leaf extensions, queued proposal validation, and past-epoch signature key checks.
pub fn decode_snapshot_verified_with_aad<P: CryptoProvider>(
    bytes: &[u8],
    storage_mac_key: &[u8; 32],
    aad: &[u8],
    expected_group_id: Option<&[u8]>,
    min_revision: u64,
) -> Result<SnapshotData> {
    decode_snapshot_inner::<P, true>(bytes, storage_mac_key, aad, expected_group_id, min_revision)
        .map(|b| *b)
}
