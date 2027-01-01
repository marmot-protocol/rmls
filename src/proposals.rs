//! RFC 9420 §12.1 + `draft-ietf-mls-extensions-11` proposals, Commit struct,
//! ProposalRef / KeyPackageRef, pending queue, and epoch-bound SelfRemove retention.

use crate::codec::{Decode, Encode, Reader, Writer};
use crate::crypto::{CryptoProvider, ref_hash};
use crate::extensions::{
    AppDataUpdateOp, ExtensionSite, reject_zero_or_component_grease, validate_component_payload,
    validate_extensions,
};
use crate::types::{
    CipherSuite, Error, Extension, KeyPackage, LeafNode, MAX_EXTENSIONS, MAX_PROPOSALS_PER_COMMIT,
    PreSharedKeyId, ProtocolVersion, Result, Sender, UpdatePath,
};

/// RFC 9420 + draft-11 proposal type constants.
pub const PROP_ADD: u16 = 1;
pub const PROP_UPDATE: u16 = 2;
pub const PROP_REMOVE: u16 = 3;
pub const PROP_PSK: u16 = 4;
pub const PROP_REINIT: u16 = 5;
pub const PROP_EXTERNAL_INIT: u16 = 6;
pub const PROP_GROUP_CONTEXT_EXTENSIONS: u16 = 7;
pub const PROP_APP_DATA_UPDATE: u16 = 8;
pub const PROP_APP_EPHEMERAL: u16 = 9;
pub const PROP_SELF_REMOVE: u16 = 10;

/// Maximum pending proposals queued per group & per sender.
pub const MAX_PENDING_TOTAL: usize = 1024;
pub const MAX_PENDING_PER_SENDER: usize = 64;

#[derive(Clone, PartialEq, Eq)]
pub struct ReInitProposal {
    pub group_id: Vec<u8>,
    pub version: ProtocolVersion,
    pub cipher_suite: CipherSuite,
    pub extensions: Vec<Extension>,
}

impl core::fmt::Debug for ReInitProposal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ReInitProposal")
            .field("group_id", &format_args!("<REDACTED: {} bytes>", self.group_id.len()))
            .field("version", &self.version)
            .field("cipher_suite", &self.cipher_suite)
            .field("extensions_len", &self.extensions.len())
            .finish()
    }
}

impl Encode for ReInitProposal {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.group_id)?;
        self.version.encode(w)?;
        self.cipher_suite.encode(w)?;
        w.write_vec(&self.extensions)
    }
}

impl Decode for ReInitProposal {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            group_id: r.read_opaque()?,
            version: ProtocolVersion::decode(r)?,
            cipher_suite: CipherSuite::decode(r)?,
            extensions: r.read_vec(MAX_EXTENSIONS)?,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub enum Proposal {
    Add(Box<KeyPackage>),
    Update(Box<LeafNode>),
    Remove(u32),
    PreSharedKey(PreSharedKeyId),
    ReInit(ReInitProposal),
    ExternalInit(Vec<u8>),
    GroupContextExtensions(Vec<Extension>),
    AppDataUpdate {
        component_id: u16,
        op: AppDataUpdateOp,
    },
    AppEphemeral {
        component_id: u16,
        data: Vec<u8>,
    },
    SelfRemove,
}

impl Proposal {
    pub const fn proposal_type(&self) -> u16 {
        match self {
            Self::Add(_) => PROP_ADD,
            Self::Update(_) => PROP_UPDATE,
            Self::Remove(_) => PROP_REMOVE,
            Self::PreSharedKey(_) => PROP_PSK,
            Self::ReInit(_) => PROP_REINIT,
            Self::ExternalInit(_) => PROP_EXTERNAL_INIT,
            Self::GroupContextExtensions(_) => PROP_GROUP_CONTEXT_EXTENSIONS,
            Self::AppDataUpdate { .. } => PROP_APP_DATA_UPDATE,
            Self::AppEphemeral { .. } => PROP_APP_EPHEMERAL,
            Self::SelfRemove => PROP_SELF_REMOVE,
        }
    }

    /// Whether this proposal type requires an `UpdatePath` in the Commit (RFC 9420 §12.4 / §17.4 + draft-11).
    pub const fn requires_path(&self) -> bool {
        matches!(
            self,
            Self::Update(_)
                | Self::Remove(_)
                | Self::ExternalInit(_)
                | Self::GroupContextExtensions(_)
                | Self::SelfRemove
        )
    }

    /// Validate structural/GREASE/component syntax of a single proposal.
    pub fn validate_syntax(&self) -> Result<()> {
        match self {
            Self::ReInit(reinit) => {
                if reinit.group_id.is_empty() {
                    return Err(Error::InvalidProposal);
                }
                validate_extensions(&reinit.extensions, ExtensionSite::GroupContext)
            }
            Self::GroupContextExtensions(exts) => {
                validate_extensions(exts, ExtensionSite::GroupContext)
            }
            Self::AppDataUpdate { component_id, op } => {
                reject_zero_or_component_grease(*component_id)?;
                if let AppDataUpdateOp::Update(data) = op {
                    validate_component_payload(*component_id, data, ExtensionSite::GroupContext)?;
                }
                Ok(())
            }
            Self::AppEphemeral { component_id, data } => {
                reject_zero_or_component_grease(*component_id)?;
                validate_component_payload(*component_id, data, ExtensionSite::AppEphemeral)
            }
            _ => Ok(()),
        }
    }
}

impl Encode for Proposal {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u16(self.proposal_type());
        match self {
            Self::Add(kp) => kp.encode(w),
            Self::Update(leaf) => leaf.encode(w),
            Self::Remove(leaf_idx) => {
                w.write_u32(*leaf_idx);
                Ok(())
            }
            Self::PreSharedKey(psk) => psk.encode(w),
            Self::ReInit(reinit) => reinit.encode(w),
            Self::ExternalInit(kem_output) => w.write_opaque(kem_output),
            Self::GroupContextExtensions(exts) => w.write_vec(exts),
            Self::AppDataUpdate { component_id, op } => {
                w.write_u16(*component_id);
                match op {
                    AppDataUpdateOp::Update(data) => {
                        w.write_u8(1);
                        w.write_opaque(data)
                    }
                    AppDataUpdateOp::Remove => {
                        w.write_u8(2);
                        Ok(())
                    }
                }
            }
            Self::AppEphemeral { component_id, data } => {
                w.write_u16(*component_id);
                w.write_opaque(data)
            }
            Self::SelfRemove => Ok(()),
        }
    }
}

impl Decode for Proposal {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let ty = r.read_u16()?;
        match ty {
            PROP_ADD => Ok(Self::Add(Box::new(KeyPackage::decode(r)?))),
            PROP_UPDATE => Ok(Self::Update(Box::new(LeafNode::decode(r)?))),
            PROP_REMOVE => Ok(Self::Remove(r.read_u32()?)),
            PROP_PSK => Ok(Self::PreSharedKey(PreSharedKeyId::decode(r)?)),
            PROP_REINIT => Ok(Self::ReInit(ReInitProposal::decode(r)?)),
            PROP_EXTERNAL_INIT => Ok(Self::ExternalInit(r.read_opaque()?)),
            PROP_GROUP_CONTEXT_EXTENSIONS => {
                Ok(Self::GroupContextExtensions(r.read_vec(MAX_EXTENSIONS)?))
            }
            PROP_APP_DATA_UPDATE => {
                let component_id = r.read_u16()?;
                let op = match r.read_u8()? {
                    1 => AppDataUpdateOp::Update(r.read_opaque()?),
                    2 => AppDataUpdateOp::Remove,
                    _ => return Err(Error::InvalidProposal),
                };
                Ok(Self::AppDataUpdate { component_id, op })
            }
            PROP_APP_EPHEMERAL => {
                let component_id = r.read_u16()?;
                let data = r.read_opaque()?;
                Ok(Self::AppEphemeral { component_id, data })
            }
            PROP_SELF_REMOVE => Ok(Self::SelfRemove),
            other => Err(Error::UnsupportedProposalType(other)),
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub enum ProposalOrRef {
    Proposal(Box<Proposal>),
    Reference(Vec<u8>),
}

impl core::fmt::Debug for ProposalOrRef {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Proposal(p) => f.debug_tuple("Proposal").field(p).finish(),
            Self::Reference(r) => f
                .debug_tuple("Reference")
                .field(&crate::codec::RedactedBytes(r.len()))
                .finish(),
        }
    }
}

impl Encode for ProposalOrRef {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        match self {
            Self::Proposal(p) => {
                w.write_u8(1);
                p.encode(w)
            }
            Self::Reference(r) => {
                w.write_u8(2);
                w.write_opaque(r)
            }
        }
    }
}

impl Decode for ProposalOrRef {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        match r.read_u8()? {
            1 => Ok(Self::Proposal(Box::new(Proposal::decode(r)?))),
            2 => Ok(Self::Reference(r.read_opaque()?)),
            _ => Err(Error::InvalidProposal),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Commit {
    pub proposals: Vec<ProposalOrRef>,
    pub path: Option<UpdatePath>,
}

impl Encode for Commit {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        if self.proposals.len() > MAX_PROPOSALS_PER_COMMIT {
            return Err(Error::LimitExceeded);
        }
        w.write_vec(&self.proposals)?;
        w.write_option(&self.path, |p, w2| p.encode(w2))
    }
}

impl Decode for Commit {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let proposals = r.read_vec(MAX_PROPOSALS_PER_COMMIT)?;
        let path = r.read_option(UpdatePath::decode)?;
        Ok(Self { proposals, path })
    }
}

/// RFC 9420 §5.2 `MakeProposalRef(AuthenticatedContent)`.
pub fn make_proposal_ref<P: CryptoProvider>(
    suite: CipherSuite,
    authenticated_content_bytes: &[u8],
) -> Result<Vec<u8>> {
    ref_hash::<P>(suite, b"MLS 1.0 Proposal Reference", authenticated_content_bytes)
}

/// RFC 9420 §5.2 `MakeKeyPackageRef(KeyPackage)`.
pub fn make_key_package_ref<P: CryptoProvider>(
    suite: CipherSuite,
    key_package_bytes: &[u8],
) -> Result<Vec<u8>> {
    ref_hash::<P>(suite, b"MLS 1.0 KeyPackage Reference", key_package_bytes)
}

/// A queued pending proposal authenticated for the current epoch.
#[derive(Clone, PartialEq, Eq)]
pub struct PendingProposal {
    pub reference: Vec<u8>,
    pub sender: Sender,
    pub proposal: Proposal,
}

impl core::fmt::Debug for Proposal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Add(kp) => f.debug_tuple("Add").field(kp).finish(),
            Self::Update(ln) => f.debug_tuple("Update").field(ln).finish(),
            Self::Remove(l) => f.debug_tuple("Remove").field(l).finish(),
            Self::PreSharedKey(psk) => f.debug_tuple("PreSharedKey").field(psk).finish(),
            Self::ReInit(r) => f.debug_tuple("ReInit").field(r).finish(),
            Self::ExternalInit(k) => write!(f, "ExternalInit(<REDACTED: {} bytes>)", k.len()),
            Self::GroupContextExtensions(exts) => f
                .debug_struct("GroupContextExtensions")
                .field("extensions_len", &exts.len())
                .field("extensions", &"<REDACTED>")
                .finish(),
            Self::AppDataUpdate { component_id, op } => {
                let (kind, len) = match op {
                    AppDataUpdateOp::Update(d) => ("Update", d.len()),
                    AppDataUpdateOp::Remove => ("Remove", 0),
                };
                f.debug_struct("AppDataUpdate")
                    .field("component_id", component_id)
                    .field("op", &kind)
                    .field("data", &format_args!("<REDACTED: {len} bytes>"))
                    .finish()
            }
            Self::AppEphemeral { component_id, data } => f
                .debug_struct("AppEphemeral")
                .field("component_id", component_id)
                .field("data", &format_args!("<REDACTED: {} bytes>", data.len()))
                .finish(),
            Self::SelfRemove => f.write_str("SelfRemove"),
        }
    }
}

impl core::fmt::Debug for crate::extensions::ComponentData {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ComponentData")
            .field("component_id", &self.component_id)
            .field("data", &crate::codec::RedactedBytes(self.data.len()))
            .finish()
    }
}

impl core::fmt::Debug for AppDataUpdateOp {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Update(d) => f
                .debug_tuple("Update")
                .field(&crate::codec::RedactedBytes(d.len()))
                .finish(),
            Self::Remove => f.write_str("Remove"),
        }
    }
}

impl core::fmt::Debug for PendingProposal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PendingProposal")
            .field("reference", &format_args!("<REDACTED: {} bytes>", self.reference.len()))
            .field("sender", &self.sender)
            .field("proposal", &self.proposal)
            .finish()
    }
}

/// Epoch-scoped pending proposal store + epoch-bound local `SelfRemove` & `Update` key retention.
#[derive(Clone, Default)]
pub struct ProposalQueue {
    pub pending: Vec<PendingProposal>,
    /// Retained local `SelfRemove` `(ProposalRef, sender_leaf)` for the current epoch.
    /// Survives `drop_proposal` / `clear_pending` so:
    /// 1. No second `SelfRemove` can be issued in the same epoch (critical for randomized ML-DSA).
    /// 2. If another member commits our already-transmitted `SelfRemove` by reference, we can still
    ///    resolve it!
    ///
    /// Cleared ONLY upon epoch transition.
    pub own_self_remove: Option<(Vec<u8>, u32)>,
    /// Pending local `propose_update` private HPKE keys `(ProposalRef, Box<leaf_sk>)`,
    /// sorted strictly ascending by `ProposalRef` bytes.
    pub pending_update_keys: Vec<(Vec<u8>, Box<crate::types::SecretArray<32>>)>,
    /// Cached encoded-byte sum of `self.pending` when `cached_len == self.pending.len()`.
    encoded_bytes: usize,
    cached_len: usize,
}

impl core::fmt::Debug for ProposalQueue {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ProposalQueue")
            .field("pending_count", &self.pending.len())
            .field("pending", &"<REDACTED>")
            .field("has_own_self_remove", &self.own_self_remove.is_some())
            .field("pending_update_keys_count", &self.pending_update_keys.len())
            .finish()
    }
}

/// Maximum total encoded bytes across all queued pending proposals in a single epoch (24 MiB),
/// keeping snapshots safely below `MAX_SNAPSHOT_BYTES` (64 MiB) even with large PQ trees.
pub const MAX_PENDING_BYTES: usize = 24 * 1024 * 1024;

impl ProposalQueue {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.pending.is_empty()
    }

    fn item_encoded_bytes(item: &PendingProposal) -> Result<usize> {
        Ok(Writer::encoded_len(&item.proposal)?
            .saturating_add(item.reference.len())
            .saturating_add(16))
    }

    pub fn check_can_add(&self, item: &PendingProposal) -> Result<()> {
        self.check_can_add_bytes(item).map(|_| ())
    }

    pub(crate) fn check_can_add_bytes(&self, item: &PendingProposal) -> Result<usize> {
        if self.pending.iter().any(|p| p.reference == item.reference) {
            return Err(Error::DuplicateProposal);
        }
        if self.pending.len() >= MAX_PENDING_TOTAL {
            return Err(Error::LimitExceeded);
        }
        let sender_count = self
            .pending
            .iter()
            .filter(|p| p.sender == item.sender)
            .count();
        if sender_count >= MAX_PENDING_PER_SENDER {
            return Err(Error::LimitExceeded);
        }
        let new_bytes = Self::item_encoded_bytes(item)?;
        let cur_bytes = if self.cached_len == self.pending.len() {
            self.encoded_bytes
        } else {
            let mut sum = 0usize;
            for p in &self.pending {
                sum = sum.saturating_add(Self::item_encoded_bytes(p)?);
            }
            sum
        };
        if cur_bytes.saturating_add(new_bytes) > MAX_PENDING_BYTES {
            return Err(Error::LimitExceeded);
        }
        Ok(new_bytes)
    }

    pub(crate) fn push_checked(&mut self, item: PendingProposal) {
        let add_bytes = Self::item_encoded_bytes(&item).unwrap_or(0);
        self.push_checked_with_bytes(item, add_bytes);
    }

    pub(crate) fn push_checked_with_bytes(&mut self, item: PendingProposal, add_bytes: usize) {
        let prev_len = self.pending.len();
        self.pending.push(item);
        if self.cached_len == prev_len {
            self.encoded_bytes = self.encoded_bytes.saturating_add(add_bytes);
            self.cached_len = self.pending.len();
        }
    }

    pub fn add(&mut self, item: PendingProposal) -> Result<()> {
        let add_bytes = self.check_can_add_bytes(&item)?;
        self.push_checked_with_bytes(item, add_bytes);
        Ok(())
    }

    /// Record local `SelfRemove` issuance for the current epoch (at most once per epoch).
    /// Validates queue capacity BEFORE setting `own_self_remove`.
    pub fn record_own_self_remove(&mut self, reference: Vec<u8>, own_leaf: u32) -> Result<()> {
        if self.own_self_remove.is_some() {
            return Err(Error::DuplicateSelfRemoveInEpoch);
        }
        self.add(PendingProposal {
            reference: reference.clone(),
            sender: Sender::Member(own_leaf),
            proposal: Proposal::SelfRemove,
        })?;
        self.own_self_remove = Some((reference, own_leaf));
        Ok(())
    }

    pub(crate) fn check_can_record_update_key(&self, reference: &[u8]) -> Result<()> {
        if self
            .pending_update_keys
            .iter()
            .any(|(r, _)| r.as_slice() == reference)
        {
            return Ok(());
        }
        if self.pending_update_keys.len() >= MAX_PENDING_PER_SENDER {
            return Err(Error::LimitExceeded);
        }
        Ok(())
    }

    pub(crate) fn record_own_update_key_checked(
        &mut self,
        reference: Vec<u8>,
        sk: crate::types::SecretArray<32>,
    ) {
        if let Some(entry) = self
            .pending_update_keys
            .iter_mut()
            .find(|(r, _)| *r == reference)
        {
            *entry.1 = sk;
            return;
        }
        self.pending_update_keys.push((reference, Box::new(sk)));
        self.pending_update_keys.sort_by(|a, b| a.0.cmp(&b.0));
    }

    pub fn record_own_update_key(
        &mut self,
        reference: Vec<u8>,
        sk: crate::types::SecretArray<32>,
    ) -> Result<()> {
        self.check_can_record_update_key(&reference)?;
        self.record_own_update_key_checked(reference, sk);
        Ok(())
    }

    pub fn get_own_update_key(&self, reference: &[u8]) -> Option<crate::types::SecretArray<32>> {
        self.pending_update_keys
            .iter()
            .find(|(r, _)| r.as_slice() == reference)
            .map(|(_, sk)| (**sk).clone())
    }

    /// Drop a single queued proposal by reference (preserves `own_self_remove` epoch binding AND
    /// `pending_update_keys` until the epoch advances so an already-sent Update echoed by the DS
    /// and committed by a peer still installs its private key cleanly).
    pub fn drop_by_ref(&mut self, reference: &[u8]) -> bool {
        let sync = self.cached_len == self.pending.len();
        let mut removed = false;
        let mut idx = 0;
        while idx < self.pending.len() {
            if self.pending[idx].reference == reference {
                let item = self.pending.remove(idx);
                if sync {
                    let b = Self::item_encoded_bytes(&item).unwrap_or(0);
                    self.encoded_bytes = self.encoded_bytes.saturating_sub(b);
                }
                removed = true;
            } else {
                idx += 1;
            }
        }
        if sync {
            self.cached_len = self.pending.len();
        }
        removed
    }

    /// Clear all queued proposals (preserves `own_self_remove` and `pending_update_keys` until
    /// epoch advance).
    pub fn clear_pending(&mut self) {
        self.pending.clear();
        self.encoded_bytes = 0;
        self.cached_len = 0;
    }

    /// Reset completely on epoch advance.
    pub fn reset_for_new_epoch(&mut self) {
        self.pending.clear();
        self.own_self_remove = None;
        self.pending_update_keys.clear();
        self.encoded_bytes = 0;
        self.cached_len = 0;
    }

    /// Resolve a `ProposalRef` from queued proposals OR the retained epoch-bound `own_self_remove`.
    pub fn resolve(&self, reference: &[u8]) -> Option<(Sender, Proposal)> {
        if let Some(p) = self.pending.iter().find(|p| p.reference == reference) {
            return Some((p.sender, p.proposal.clone()));
        }
        if let Some((ref sr_ref, own_leaf)) = self.own_self_remove
            && sr_ref == reference
        {
            return Some((Sender::Member(own_leaf), Proposal::SelfRemove));
        }
        None
    }

    /// Return all pending `SelfRemove` references from other members (`Sender::Member(l), l != own_leaf`).
    pub fn other_pending_self_remove_refs(&self, own_leaf: u32) -> Vec<Vec<u8>> {
        self.pending
            .iter()
            .filter(|p| {
                matches!(p.proposal, Proposal::SelfRemove)
                    && matches!(p.sender, Sender::Member(l) if l != own_leaf)
            })
            .map(|p| p.reference.clone())
            .collect()
    }
}
