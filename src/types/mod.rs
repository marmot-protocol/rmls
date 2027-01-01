//! Core RFC 9420, draft-ietf-mls-extensions-11, and draft-ietf-mls-pq-ciphersuites-08 types.
//! Hand-written zero-proc-macro codec implementations and ZeroizeOnDrop secret wrappers.

pub mod wire;
pub use wire::*;

use core::fmt;
#[cfg(not(kani))]
use zeroize::Zeroize;

use crate::codec::{Decode, Encode, Reader, Writer};

pub const MAX_EXTENSIONS: usize = 256;
pub const MAX_CAPABILITIES: usize = 256;
pub const MAX_CERT_CHAIN: usize = 32;
pub const MAX_UNMERGED_LEAVES: usize = 4096;
pub const MAX_PROPOSALS_PER_COMMIT: usize = 4097;
pub const MAX_PSKS: usize = 1024;
pub const MAX_TREE_NODES: usize = 8191;

/// Library error enum (hand-written, zero proc-macros).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    UnexpectedEof,
    TrailingData,
    NonMinimalVarint,
    InvalidVarintPrefix,
    InvalidOptionTag,
    ZeroLengthElement,
    InvalidLength,
    LengthOverflow,
    LimitExceeded,
    UnsupportedProtocolVersion(u16),
    UnsupportedCipherSuite(u16),
    UnsupportedWireFormat(u16),
    UnsupportedContentType(u8),
    UnsupportedSenderType(u8),
    UnsupportedLeafNodeSource(u8),
    UnsupportedCredentialType(u16),
    UnsupportedProposalType(u16),
    UnsupportedPskType(u8),
    UnsupportedResumptionUsage(u8),
    UnsupportedExtension(u16),
    GreaseNotAllowed(u16),
    ZeroIdNotAllowed,
    TreeMathOverflow,
    InvalidTreeSize,
    NotALeaf,
    LeafHasNoChildren,
    NodeOutOfBounds,
    RootHasNoParent,
    EmptyRightHalfTree,
    InvalidTreeTruncation,
    DuplicateKeyInTree,
    InvalidParentHash,
    InvalidTreeHash,
    InvalidUnmergedLeaves,
    InvalidLeafNode,
    InvalidKeyPackage,
    ExpiredLifetime,
    CryptoError,
    InvalidKeyLength,
    InvalidPublicKey,
    InvalidSignature,
    InvalidMac,
    DecryptionFailed,
    NonzeroPadding,
    ReuseGuardMismatch,
    GenerationOutOfRange,
    GenerationAlreadyConsumed,
    OwnRatchetSkippedSlotForbidden,
    RevisionOverflow,
    InvalidSender,
    InvalidEpoch,
    GroupIdMismatch,
    CipherSuiteMismatch,
    DuplicateProposal,
    ConflictingProposals,
    InvalidProposal,
    MissingUpdatePath,
    UnexpectedUpdatePath,
    MissingSelfRemove,
    DuplicateSelfRemoveInEpoch,
    PendingProposalsBlockApplication,
    InvalidExtension,
    DuplicateExtension,
    MissingRequiredComponent(u16),
    InvalidSafeAad,
    InvalidAppAck,
    InvalidMediaType,
    GroupContextExtensionsModifiedDictionary,
    InvalidWelcome,
    NoMatchingEncryptedSecrets,
    MissingPsk,
    PolicyRejected,
    GroupSuspended,
    GroupEvicted,
    StaleStagedCommit,
    InvalidSnapshot,
    UnknownCriticalTlv(u16),
    NonCanonicalSnapshotSlot,
    SnapshotRevisionRollback,
    ExternalCommitError,
    ReInitError,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for Error {}

pub type Result<T> = core::result::Result<T, Error>;

/// Non-Copy, heap-allocated secret buffer wiped on drop.
#[derive(Clone)]
pub struct SecretBytes {
    inner: Vec<u8>,
}

impl SecretBytes {
    #[inline]
    pub fn new(bytes: Vec<u8>) -> Self {
        Self { inner: bytes }
    }

    #[inline]
    pub fn from_slice(slice: &[u8]) -> Self {
        Self {
            inner: slice.to_vec(),
        }
    }

    #[inline]
    pub fn zeroed(len: usize) -> Self {
        Self {
            inner: vec![0u8; len],
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.inner
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.inner
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }
}

impl Drop for SecretBytes {
    fn drop(&mut self) {
        #[cfg(not(kani))]
        self.inner.zeroize();
    }
}

impl zeroize::ZeroizeOnDrop for SecretBytes {}

impl subtle::ConstantTimeEq for SecretBytes {
    #[inline]
    fn ct_eq(&self, other: &Self) -> subtle::Choice {
        self.inner.as_slice().ct_eq(other.inner.as_slice())
    }
}

impl AsRef<[u8]> for SecretBytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        &self.inner
    }
}

impl core::ops::Deref for SecretBytes {
    type Target = [u8];
    #[inline]
    fn deref(&self) -> &[u8] {
        &self.inner
    }
}

impl fmt::Debug for SecretBytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SecretBytes([REDACTED; {}])", self.inner.len())
    }
}

/// Non-Copy fixed-size secret array wiped on drop.
#[derive(Clone)]
pub struct SecretArray<const N: usize> {
    inner: [u8; N],
}

impl<const N: usize> SecretArray<N> {
    #[inline]
    pub fn new(inner: [u8; N]) -> Self {
        Self { inner }
    }

    #[inline]
    pub fn zeroed() -> Self {
        Self { inner: [0u8; N] }
    }

    #[inline]
    pub fn from_slice(slice: &[u8]) -> Result<Self> {
        if slice.len() != N {
            return Err(Error::InvalidKeyLength);
        }
        let mut inner = [0u8; N];
        inner.copy_from_slice(slice);
        Ok(Self { inner })
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.inner
    }

    #[inline]
    pub fn as_array(&self) -> &[u8; N] {
        &self.inner
    }

    #[inline]
    pub fn as_mut_array(&mut self) -> &mut [u8; N] {
        &mut self.inner
    }
}

impl<const N: usize> Drop for SecretArray<N> {
    fn drop(&mut self) {
        #[cfg(not(kani))]
        self.inner.zeroize();
    }
}

impl<const N: usize> zeroize::ZeroizeOnDrop for SecretArray<N> {}

impl<const N: usize> subtle::ConstantTimeEq for SecretArray<N> {
    #[inline]
    fn ct_eq(&self, other: &Self) -> subtle::Choice {
        self.inner.as_slice().ct_eq(other.inner.as_slice())
    }
}

impl<const N: usize> fmt::Debug for SecretArray<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SecretArray([REDACTED; {N}])")
    }
}

/// RFC 9420 §13.5 GREASE values: 15 values `0x0A0A, 0x1A1A, ..., 0xEAEA` (`0xFAFA` is private use).
#[inline]
pub const fn is_rfc9420_grease(v: u16) -> bool {
    let hi = (v >> 8) as u8;
    let lo = (v & 0xff) as u8;
    hi == lo && (lo & 0x0f) == 0x0a && v <= 0xeaea
}

/// `draft-ietf-mls-extensions-11` §§5.2, 7.5 component GREASE values: 8 values
/// `0x0A0A, 0x1A1A, ..., 0x7A7A` (`0x8000..=0xFFFF` are private use).
#[inline]
pub const fn is_component_grease(v: u16) -> bool {
    let hi = (v >> 8) as u8;
    let lo = (v & 0xff) as u8;
    hi == lo && (lo & 0x0f) == 0x0a && v <= 0x7a7a
}

/// Alias for `is_rfc9420_grease` (RFC 9420 §13.5 15-value GREASE set).
#[inline]
pub const fn is_grease(v: u16) -> bool {
    is_rfc9420_grease(v)
}

/// Exact 4 cipher suites (RFC 9420 + draft-ietf-mls-pq-ciphersuites-08).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u16)]
pub enum CipherSuite {
    Mls128DhkemX25519Aes128GcmSha256Ed25519 = 0x0001,
    Mls128DhkemX25519Chacha20Poly1305Sha256Ed25519 = 0x0003,
    Mls128XwingAes128GcmSha256Ed25519 = 0x0010,
    Mls128XwingChacha20Poly1305Sha384MlDsa44 = 0x0020,
}

impl CipherSuite {
    /// Deprecated alias kept for source compatibility with callers written before the
    /// `draft-ietf-mls-pq-ciphersuites-08` `MLS_128_…` naming alignment (F-25).
    #[deprecated(
        note = "Renamed to Mls128XwingChacha20Poly1305Sha384MlDsa44 per draft-ietf-mls-pq-ciphersuites-08"
    )]
    #[allow(non_upper_case_globals)]
    pub const Mls256XwingChacha20Poly1305Sha384MlDsa44: Self =
        Self::Mls128XwingChacha20Poly1305Sha384MlDsa44;

    pub const ALL: [CipherSuite; 4] = [
        Self::Mls128DhkemX25519Aes128GcmSha256Ed25519,
        Self::Mls128DhkemX25519Chacha20Poly1305Sha256Ed25519,
        Self::Mls128XwingAes128GcmSha256Ed25519,
        Self::Mls128XwingChacha20Poly1305Sha384MlDsa44,
    ];

    pub const fn from_u16(v: u16) -> Result<Self> {
        match v {
            0x0001 => Ok(Self::Mls128DhkemX25519Aes128GcmSha256Ed25519),
            0x0003 => Ok(Self::Mls128DhkemX25519Chacha20Poly1305Sha256Ed25519),
            0x0010 => Ok(Self::Mls128XwingAes128GcmSha256Ed25519),
            0x0020 => Ok(Self::Mls128XwingChacha20Poly1305Sha384MlDsa44),
            _ => Err(Error::UnsupportedCipherSuite(v)),
        }
    }

    #[inline]
    pub const fn id(self) -> u16 {
        self as u16
    }

    #[inline]
    pub const fn hash_len(self) -> usize {
        match self {
            Self::Mls128XwingChacha20Poly1305Sha384MlDsa44 => 48,
            _ => 32,
        }
    }

    #[inline]
    pub const fn aead_key_len(self) -> usize {
        match self {
            Self::Mls128DhkemX25519Aes128GcmSha256Ed25519
            | Self::Mls128XwingAes128GcmSha256Ed25519 => 16,
            Self::Mls128DhkemX25519Chacha20Poly1305Sha256Ed25519
            | Self::Mls128XwingChacha20Poly1305Sha384MlDsa44 => 32,
        }
    }

    #[inline]
    pub const fn aead_nonce_len(self) -> usize {
        12
    }

    #[inline]
    pub const fn aead_tag_len(self) -> usize {
        16
    }

    #[inline]
    pub const fn kem_id(self) -> u16 {
        match self {
            Self::Mls128DhkemX25519Aes128GcmSha256Ed25519
            | Self::Mls128DhkemX25519Chacha20Poly1305Sha256Ed25519 => 0x0020,
            Self::Mls128XwingAes128GcmSha256Ed25519
            | Self::Mls128XwingChacha20Poly1305Sha384MlDsa44 => 0x647a,
        }
    }

    #[inline]
    pub const fn kdf_id(self) -> u16 {
        match self {
            Self::Mls128XwingChacha20Poly1305Sha384MlDsa44 => 0x0002,
            _ => 0x0001,
        }
    }

    #[inline]
    pub const fn aead_id(self) -> u16 {
        match self {
            Self::Mls128DhkemX25519Aes128GcmSha256Ed25519
            | Self::Mls128XwingAes128GcmSha256Ed25519 => 0x0001,
            Self::Mls128DhkemX25519Chacha20Poly1305Sha256Ed25519
            | Self::Mls128XwingChacha20Poly1305Sha384MlDsa44 => 0x0003,
        }
    }

    #[inline]
    pub const fn is_xwing(self) -> bool {
        matches!(
            self,
            Self::Mls128XwingAes128GcmSha256Ed25519
                | Self::Mls128XwingChacha20Poly1305Sha384MlDsa44
        )
    }

    #[inline]
    pub const fn is_mldsa44(self) -> bool {
        matches!(self, Self::Mls128XwingChacha20Poly1305Sha384MlDsa44)
    }

    #[inline]
    pub const fn hpke_pk_len(self) -> usize {
        if self.is_xwing() { 1216 } else { 32 }
    }

    #[inline]
    pub const fn hpke_sk_len(self) -> usize {
        32
    }

    #[inline]
    pub const fn hpke_ct_len(self) -> usize {
        if self.is_xwing() { 1120 } else { 32 }
    }

    #[inline]
    pub const fn sig_pk_len(self) -> usize {
        if self.is_mldsa44() { 1312 } else { 32 }
    }

    #[inline]
    pub const fn sig_len(self) -> usize {
        if self.is_mldsa44() { 2420 } else { 64 }
    }
}

impl Encode for CipherSuite {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u16(*self as u16);
        Ok(())
    }
}

impl Decode for CipherSuite {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Self::from_u16(r.read_u16()?)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u16)]
pub enum ProtocolVersion {
    Mls10 = 1,
}

impl ProtocolVersion {
    pub const fn from_u16(v: u16) -> Result<Self> {
        match v {
            1 => Ok(Self::Mls10),
            _ => Err(Error::UnsupportedProtocolVersion(v)),
        }
    }
}

impl Encode for ProtocolVersion {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u16(*self as u16);
        Ok(())
    }
}

impl Decode for ProtocolVersion {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Self::from_u16(r.read_u16()?)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u16)]
pub enum WireFormat {
    PublicMessage = 1,
    PrivateMessage = 2,
    Welcome = 3,
    GroupInfo = 4,
    KeyPackage = 5,
}

impl WireFormat {
    pub const fn from_u16(v: u16) -> Result<Self> {
        match v {
            1 => Ok(Self::PublicMessage),
            2 => Ok(Self::PrivateMessage),
            3 => Ok(Self::Welcome),
            4 => Ok(Self::GroupInfo),
            5 => Ok(Self::KeyPackage),
            _ => Err(Error::UnsupportedWireFormat(v)),
        }
    }
}

impl Encode for WireFormat {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u16(*self as u16);
        Ok(())
    }
}

impl Decode for WireFormat {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Self::from_u16(r.read_u16()?)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ContentType {
    Application = 1,
    Proposal = 2,
    Commit = 3,
}

impl ContentType {
    pub const fn from_u8(v: u8) -> Result<Self> {
        match v {
            1 => Ok(Self::Application),
            2 => Ok(Self::Proposal),
            3 => Ok(Self::Commit),
            _ => Err(Error::UnsupportedContentType(v)),
        }
    }
}

impl Encode for ContentType {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u8(*self as u8);
        Ok(())
    }
}

impl Decode for ContentType {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Self::from_u8(r.read_u8()?)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SenderType {
    Member = 1,
    External = 2,
    NewMemberProposal = 3,
    NewMemberCommit = 4,
}

impl SenderType {
    pub const fn from_u8(v: u8) -> Result<Self> {
        match v {
            1 => Ok(Self::Member),
            2 => Ok(Self::External),
            3 => Ok(Self::NewMemberProposal),
            4 => Ok(Self::NewMemberCommit),
            _ => Err(Error::UnsupportedSenderType(v)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Sender {
    Member(u32),
    External(u32),
    NewMemberProposal,
    NewMemberCommit,
}

impl Sender {
    pub const fn sender_type(&self) -> SenderType {
        match self {
            Self::Member(_) => SenderType::Member,
            Self::External(_) => SenderType::External,
            Self::NewMemberProposal => SenderType::NewMemberProposal,
            Self::NewMemberCommit => SenderType::NewMemberCommit,
        }
    }
}

impl Encode for Sender {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u8(self.sender_type() as u8);
        match *self {
            Self::Member(idx) | Self::External(idx) => w.write_u32(idx),
            Self::NewMemberProposal | Self::NewMemberCommit => {}
        }
        Ok(())
    }
}

impl Decode for Sender {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        match SenderType::from_u8(r.read_u8()?)? {
            SenderType::Member => Ok(Self::Member(r.read_u32()?)),
            SenderType::External => Ok(Self::External(r.read_u32()?)),
            SenderType::NewMemberProposal => Ok(Self::NewMemberProposal),
            SenderType::NewMemberCommit => Ok(Self::NewMemberCommit),
        }
    }
}

/// Lightweight routing header extracted by `peek_wire_header` without loading group state.
#[derive(Clone, PartialEq, Eq)]
pub struct WireHeader {
    pub version: ProtocolVersion,
    pub wire_format: WireFormat,
    pub group_id: Option<Vec<u8>>,
    pub epoch: Option<u64>,
    pub content_type: Option<ContentType>,
    pub sender: Option<Sender>,
    pub cipher_suite: Option<CipherSuite>,
}

/// RFC 9420 §5.3 + §17.5 private-use credentials (`0xf000..=0xffff`).
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Credential {
    Basic(Vec<u8>),
    X509(Vec<Vec<u8>>),
    PrivateUse { credential_type: u16, data: Vec<u8> },
}

impl Credential {
    pub const BASIC_TYPE: u16 = 0x0001;
    pub const X509_TYPE: u16 = 0x0002;

    pub const fn credential_type(&self) -> u16 {
        match self {
            Self::Basic(_) => Self::BASIC_TYPE,
            Self::X509(_) => Self::X509_TYPE,
            Self::PrivateUse { credential_type, .. } => *credential_type,
        }
    }
}

impl Encode for Credential {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u16(self.credential_type());
        match self {
            Self::Basic(id) => w.write_opaque(id),
            Self::X509(certs) => {
                if certs.is_empty() {
                    return Err(Error::InvalidLeafNode);
                }
                if certs.len() > MAX_CERT_CHAIN {
                    return Err(Error::LimitExceeded);
                }
                w.write_sub(|sub| {
                    for cert in certs {
                        sub.write_opaque(cert)?;
                    }
                    Ok(())
                })
            }
            Self::PrivateUse { credential_type, data } => {
                if *credential_type < 0xf000 || data.is_empty() {
                    return Err(Error::UnsupportedCredentialType(*credential_type));
                }
                w.write_opaque(data)
            }
        }
    }
}

impl Decode for Credential {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let ty = r.read_u16()?;
        match ty {
            Self::BASIC_TYPE => Ok(Self::Basic(r.read_opaque()?)),
            Self::X509_TYPE => {
                let certs = r.read_vec_bounded(MAX_CERT_CHAIN, |sub| sub.read_opaque())?;
                if certs.is_empty() {
                    return Err(Error::InvalidLeafNode);
                }
                Ok(Self::X509(certs))
            }
            0xf000..=0xffff => {
                let data = r.read_opaque()?;
                if data.is_empty() {
                    return Err(Error::InvalidLeafNode);
                }
                Ok(Self::PrivateUse {
                    credential_type: ty,
                    data,
                })
            }
            _ => Err(Error::UnsupportedCredentialType(ty)),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Extension {
    pub extension_type: u16,
    pub extension_data: Vec<u8>,
}

impl Extension {
    pub const APPLICATION_ID: u16 = 0x0001;
    pub const RATCHET_TREE: u16 = 0x0002;
    pub const REQUIRED_CAPABILITIES: u16 = 0x0003;
    pub const EXTERNAL_PUB: u16 = 0x0004;
    pub const EXTERNAL_SENDERS: u16 = 0x0005;
    pub const APP_DATA_DICTIONARY: u16 = 0x0006;
    pub const LAST_RESORT_LEGACY: u16 = 0x000a;
}

impl Encode for Extension {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u16(self.extension_type);
        w.write_opaque(&self.extension_data)
    }
}

impl Decode for Extension {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            extension_type: r.read_u16()?,
            extension_data: r.read_opaque()?,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Capabilities {
    pub versions: Vec<u16>,
    pub cipher_suites: Vec<u16>,
    pub extensions: Vec<u16>,
    pub proposals: Vec<u16>,
    pub credentials: Vec<u16>,
}

impl Capabilities {
    pub fn default_for_suite(suite: CipherSuite) -> Self {
        Self {
            versions: vec![ProtocolVersion::Mls10 as u16],
            cipher_suites: vec![suite.id()],
            extensions: vec![],
            proposals: vec![],
            credentials: vec![Credential::BASIC_TYPE],
        }
    }
}

impl Encode for Capabilities {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        if self.versions.len() > MAX_CAPABILITIES
            || self.cipher_suites.len() > MAX_CAPABILITIES
            || self.extensions.len() > MAX_CAPABILITIES
            || self.proposals.len() > MAX_CAPABILITIES
            || self.credentials.len() > MAX_CAPABILITIES
        {
            return Err(Error::LimitExceeded);
        }
        w.write_u16_vec(&self.versions)?;
        w.write_u16_vec(&self.cipher_suites)?;
        w.write_u16_vec(&self.extensions)?;
        w.write_u16_vec(&self.proposals)?;
        w.write_u16_vec(&self.credentials)
    }
}

impl Decode for Capabilities {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            versions: r.read_u16_vec(MAX_CAPABILITIES)?,
            cipher_suites: r.read_u16_vec(MAX_CAPABILITIES)?,
            extensions: r.read_u16_vec(MAX_CAPABILITIES)?,
            proposals: r.read_u16_vec(MAX_CAPABILITIES)?,
            credentials: r.read_u16_vec(MAX_CAPABILITIES)?,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Lifetime {
    pub not_before: u64,
    pub not_after: u64,
}

impl Lifetime {
    pub fn is_valid_at(&self, now_secs: u64) -> bool {
        self.not_before <= now_secs && now_secs <= self.not_after
    }
}

impl Encode for Lifetime {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u64(self.not_before);
        w.write_u64(self.not_after);
        Ok(())
    }
}

impl Decode for Lifetime {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            not_before: r.read_u64()?,
            not_after: r.read_u64()?,
        })
    }
}
