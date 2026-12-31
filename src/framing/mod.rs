//! RFC 9420 §6 Message Framing, `peek_wire_header`, PublicMessage & PrivateMessage protection.
//! Enforces:
//! - `NonzeroPadding` rejected BEFORE signature verification and BEFORE ratchet advance (zero burn).
//! - `SafeAAD` validation when negotiated in `GroupContext`.
//! - Constant-time membership tag verification.

mod protect;
pub use protect::{
    UnprotectedPrivateMessage, protect_private_message, protect_private_message_peek,
    protect_public_message, sign_framed_content, sign_framed_content_cached,
    unprotect_private_message_peek, unprotect_private_message_peek_fast,
    unprotect_private_message_peek_with_sig_key, unprotect_public_message,
};

use crate::codec::{Decode, Encode, Reader, SecretWriter, Writer, opaque_wire_len};
use crate::proposals::{Commit, Proposal};
use crate::types::{
    CipherSuite, ContentType, Error, GroupContext, GroupInfo, KeyPackage, ProtocolVersion, Result,
    SecretBytes, Sender, Welcome, WireFormat, WireHeader,
};

#[derive(Clone, PartialEq, Eq)]
pub enum FramedContentBody {
    Application(Vec<u8>),
    Proposal(Box<Proposal>),
    Commit(Box<Commit>),
}

impl core::fmt::Debug for FramedContentBody {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Application(d) => write!(f, "Application(<REDACTED: {} bytes>)", d.len()),
            Self::Proposal(p) => f.debug_tuple("Proposal").field(p).finish(),
            Self::Commit(c) => f
                .debug_struct("Commit")
                .field("proposals_len", &c.proposals.len())
                .field("has_path", &c.path.is_some())
                .finish(),
        }
    }
}

impl FramedContentBody {
    pub const fn content_type(&self) -> ContentType {
        match self {
            Self::Application(_) => ContentType::Application,
            Self::Proposal(_) => ContentType::Proposal,
            Self::Commit(_) => ContentType::Commit,
        }
    }

    pub fn encode_body(&self, w: &mut Writer) -> Result<()> {
        match self {
            Self::Application(data) => w.write_opaque(data),
            Self::Proposal(p) => p.encode(w),
            Self::Commit(c) => c.encode(w),
        }
    }

    pub fn decode_body(ct: ContentType, r: &mut Reader<'_>) -> Result<Self> {
        match ct {
            ContentType::Application => Ok(Self::Application(r.read_opaque()?)),
            ContentType::Proposal => Ok(Self::Proposal(Box::new(Proposal::decode(r)?))),
            ContentType::Commit => Ok(Self::Commit(Box::new(Commit::decode(r)?))),
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct FramedContent {
    pub group_id: Vec<u8>,
    pub epoch: u64,
    pub sender: Sender,
    pub authenticated_data: Vec<u8>,
    pub body: FramedContentBody,
}

impl core::fmt::Debug for FramedContent {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("FramedContent")
            .field("group_id", &format_args!("<REDACTED: {} bytes>", self.group_id.len()))
            .field("epoch", &"<REDACTED>")
            .field("sender", &self.sender)
            .field(
                "authenticated_data",
                &format_args!("<REDACTED: {} bytes>", self.authenticated_data.len()),
            )
            .field("body", &self.body)
            .finish()
    }
}

impl FramedContent {
    pub const fn content_type(&self) -> ContentType {
        self.body.content_type()
    }

    /// Encode `FramedContentTBS` (RFC 9420 §6.1).
    pub fn encode_tbs(
        &self,
        wire_format: WireFormat,
        group_context: Option<&GroupContext>,
    ) -> Result<Vec<u8>> {
        let mut w = Writer::new();
        ProtocolVersion::Mls10.encode(&mut w)?;
        wire_format.encode(&mut w)?;
        self.encode(&mut w)?;
        match self.sender {
            Sender::Member(_) | Sender::NewMemberCommit => {
                let gc = group_context.ok_or(Error::InvalidSender)?;
                gc.encode(&mut w)?;
            }
            Sender::External(_) | Sender::NewMemberProposal => {}
        }
        Ok(w.into_bytes())
    }

    /// Encode `FramedContentTBS` using pre-encoded `group_context_bytes` (zero per-message GC serialization).
    pub fn encode_tbs_with_gc_bytes(
        &self,
        wire_format: WireFormat,
        group_context_bytes: Option<&[u8]>,
    ) -> Result<Vec<u8>> {
        let mut w = Writer::with_capacity(
            64 + self.group_id.len()
                + self.authenticated_data.len()
                + group_context_bytes.map_or(0, <[u8]>::len),
        );
        ProtocolVersion::Mls10.encode(&mut w)?;
        wire_format.encode(&mut w)?;
        self.encode(&mut w)?;
        match self.sender {
            Sender::Member(_) | Sender::NewMemberCommit => {
                let gc = group_context_bytes.ok_or(Error::InvalidSender)?;
                w.write_bytes(gc);
            }
            Sender::External(_) | Sender::NewMemberProposal => {}
        }
        Ok(w.into_bytes())
    }

    /// Encode `FramedContentTBS` into a zeroizing `SecretBytes` buffer using pre-encoded
    /// `group_context_bytes` (prevents unzeroized application plaintext copies in `tbs`, F-16).
    pub fn encode_tbs_secret_with_gc_bytes(
        &self,
        wire_format: WireFormat,
        group_context_bytes: Option<&[u8]>,
    ) -> Result<SecretBytes> {
        let body_est = match &self.body {
            FramedContentBody::Application(data) => opaque_wire_len(data.len()),
            _ => 256,
        };
        let cap = 2
            + 2
            + opaque_wire_len(self.group_id.len())
            + 8
            + 5
            + opaque_wire_len(self.authenticated_data.len())
            + 1
            + body_est
            + group_context_bytes.map_or(0, <[u8]>::len);
        let mut sw = SecretWriter::with_capacity(cap);
        {
            let w = sw.writer();
            ProtocolVersion::Mls10.encode(w)?;
            wire_format.encode(w)?;
            self.encode(w)?;
            match self.sender {
                Sender::Member(_) | Sender::NewMemberCommit => {
                    let gc = group_context_bytes.ok_or(Error::InvalidSender)?;
                    w.write_bytes(gc);
                }
                Sender::External(_) | Sender::NewMemberProposal => {}
            }
        }
        Ok(sw.into_secret_bytes())
    }

    /// Encode `FramedContentTBS` into a zeroizing `SecretBytes` buffer.
    pub fn encode_tbs_secret(
        &self,
        wire_format: WireFormat,
        group_context: Option<&GroupContext>,
    ) -> Result<SecretBytes> {
        let gc_bytes = match self.sender {
            Sender::Member(_) | Sender::NewMemberCommit => {
                Some(group_context.ok_or(Error::InvalidSender)?.to_bytes()?)
            }
            Sender::External(_) | Sender::NewMemberProposal => None,
        };
        self.encode_tbs_secret_with_gc_bytes(wire_format, gc_bytes.as_deref())
    }
}

impl Encode for FramedContent {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.group_id)?;
        w.write_u64(self.epoch);
        self.sender.encode(w)?;
        w.write_opaque(&self.authenticated_data)?;
        self.content_type().encode(w)?;
        self.body.encode_body(w)
    }
}

impl Decode for FramedContent {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let group_id = r.read_opaque()?;
        let epoch = r.read_u64()?;
        let sender = Sender::decode(r)?;
        let authenticated_data = r.read_opaque()?;
        let ct = ContentType::decode(r)?;
        let body = FramedContentBody::decode_body(ct, r)?;
        Ok(Self {
            group_id,
            epoch,
            sender,
            authenticated_data,
            body,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct FramedContentAuthData {
    pub signature: Vec<u8>,
    pub confirmation_tag: Option<Vec<u8>>,
}

impl core::fmt::Debug for FramedContentAuthData {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("FramedContentAuthData")
            .field("signature", &crate::codec::RedactedBytes(self.signature.len()))
            .field(
                "confirmation_tag",
                &self
                    .confirmation_tag
                    .as_ref()
                    .map(|t| crate::codec::RedactedBytes(t.len())),
            )
            .finish()
    }
}

impl FramedContentAuthData {
    pub fn encode_for(&self, ct: ContentType, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.signature)?;
        if ct == ContentType::Commit {
            let tag = self.confirmation_tag.as_ref().ok_or(Error::InvalidMac)?;
            w.write_opaque(tag)?;
        }
        Ok(())
    }

    pub fn decode_for(ct: ContentType, r: &mut Reader<'_>) -> Result<Self> {
        let signature = r.read_opaque()?;
        let confirmation_tag = if ct == ContentType::Commit {
            Some(r.read_opaque()?)
        } else {
            None
        };
        Ok(Self {
            signature,
            confirmation_tag,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthenticatedContent {
    pub wire_format: WireFormat,
    pub content: FramedContent,
    pub auth: FramedContentAuthData,
}

impl Encode for AuthenticatedContent {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        self.wire_format.encode(w)?;
        self.content.encode(w)?;
        self.auth.encode_for(self.content.content_type(), w)
    }
}

impl Decode for AuthenticatedContent {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let wire_format = WireFormat::decode(r)?;
        let content = FramedContent::decode(r)?;
        let auth = FramedContentAuthData::decode_for(content.content_type(), r)?;
        Ok(Self {
            wire_format,
            content,
            auth,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct PublicMessage {
    pub content: FramedContent,
    pub auth: FramedContentAuthData,
    pub membership_tag: Option<Vec<u8>>,
}

impl core::fmt::Debug for PublicMessage {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PublicMessage")
            .field("content", &self.content)
            .field("signature_len", &self.auth.signature.len())
            .field("has_confirmation_tag", &self.auth.confirmation_tag.is_some())
            .field("has_membership_tag", &self.membership_tag.is_some())
            .finish()
    }
}

impl Encode for PublicMessage {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        self.content.encode(w)?;
        self.auth.encode_for(self.content.content_type(), w)?;
        if matches!(self.content.sender, Sender::Member(_)) {
            let tag = self.membership_tag.as_ref().ok_or(Error::InvalidMac)?;
            w.write_opaque(tag)?;
        }
        Ok(())
    }
}

impl Decode for PublicMessage {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let content = FramedContent::decode(r)?;
        let auth = FramedContentAuthData::decode_for(content.content_type(), r)?;
        let membership_tag = if matches!(content.sender, Sender::Member(_)) {
            Some(r.read_opaque()?)
        } else {
            None
        };
        Ok(Self {
            content,
            auth,
            membership_tag,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct PrivateMessage {
    pub group_id: Vec<u8>,
    pub epoch: u64,
    pub content_type: ContentType,
    pub authenticated_data: Vec<u8>,
    pub encrypted_sender_data: Vec<u8>,
    pub ciphertext: Vec<u8>,
}

impl core::fmt::Debug for PrivateMessage {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PrivateMessage")
            .field("group_id", &format_args!("<REDACTED: {} bytes>", self.group_id.len()))
            .field("epoch", &"<REDACTED>")
            .field("content_type", &self.content_type)
            .field(
                "authenticated_data",
                &format_args!("<REDACTED: {} bytes>", self.authenticated_data.len()),
            )
            .field(
                "encrypted_sender_data",
                &format_args!("<REDACTED: {} bytes>", self.encrypted_sender_data.len()),
            )
            .field("ciphertext", &format_args!("<REDACTED: {} bytes>", self.ciphertext.len()))
            .finish()
    }
}

impl Encode for PrivateMessage {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.group_id)?;
        w.write_u64(self.epoch);
        self.content_type.encode(w)?;
        w.write_opaque(&self.authenticated_data)?;
        w.write_opaque(&self.encrypted_sender_data)?;
        w.write_opaque(&self.ciphertext)
    }
}

impl Decode for PrivateMessage {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            group_id: r.read_opaque()?,
            epoch: r.read_u64()?,
            content_type: ContentType::decode(r)?,
            authenticated_data: r.read_opaque()?,
            encrypted_sender_data: r.read_opaque()?,
            ciphertext: r.read_opaque()?,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SenderData {
    pub leaf_index: u32,
    pub generation: u32,
    pub reuse_guard: [u8; 4],
}

impl core::fmt::Debug for SenderData {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SenderData")
            .field("leaf_index", &self.leaf_index)
            .field("generation", &self.generation)
            .field("reuse_guard", &"[REDACTED]")
            .finish()
    }
}

impl SenderData {
    /// Encode `SenderData` directly into a 12-byte stack `SecretArray<12>` (zero heap allocation, F-33).
    pub fn to_secret_array(&self) -> crate::types::SecretArray<12> {
        let mut out = crate::types::SecretArray::<12>::zeroed();
        let b = out.as_mut_array();
        b[0..4].copy_from_slice(&self.leaf_index.to_be_bytes());
        b[4..8].copy_from_slice(&self.generation.to_be_bytes());
        b[8..12].copy_from_slice(&self.reuse_guard);
        out
    }
}

impl Encode for SenderData {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u32(self.leaf_index);
        w.write_u32(self.generation);
        w.write_bytes(&self.reuse_guard);
        Ok(())
    }
}

impl Decode for SenderData {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            leaf_index: r.read_u32()?,
            generation: r.read_u32()?,
            reuse_guard: r.read_fixed::<4>()?,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MlsMessageBody {
    PublicMessage(Box<PublicMessage>),
    PrivateMessage(Box<PrivateMessage>),
    Welcome(Box<Welcome>),
    GroupInfo(Box<GroupInfo>),
    KeyPackage(Box<KeyPackage>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MlsMessage {
    pub version: ProtocolVersion,
    pub body: MlsMessageBody,
}

impl MlsMessage {
    pub const fn wire_format(&self) -> WireFormat {
        match &self.body {
            MlsMessageBody::PublicMessage(_) => WireFormat::PublicMessage,
            MlsMessageBody::PrivateMessage(_) => WireFormat::PrivateMessage,
            MlsMessageBody::Welcome(_) => WireFormat::Welcome,
            MlsMessageBody::GroupInfo(_) => WireFormat::GroupInfo,
            MlsMessageBody::KeyPackage(_) => WireFormat::KeyPackage,
        }
    }
}

impl Encode for MlsMessage {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        self.version.encode(w)?;
        self.wire_format().encode(w)?;
        match &self.body {
            MlsMessageBody::PublicMessage(m) => m.encode(w),
            MlsMessageBody::PrivateMessage(m) => m.encode(w),
            MlsMessageBody::Welcome(m) => m.encode(w),
            MlsMessageBody::GroupInfo(m) => m.encode(w),
            MlsMessageBody::KeyPackage(m) => m.encode(w),
        }
    }
}

impl Decode for MlsMessage {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        // Aggregate wire input cap matching MAX_TREE_WIRE_BYTES (64 MiB, F-40).
        if r.remaining() > crate::tree::MAX_TREE_WIRE_BYTES {
            return Err(Error::LimitExceeded);
        }
        let version = ProtocolVersion::decode(r)?;
        let wf = WireFormat::decode(r)?;
        let body = match wf {
            WireFormat::PublicMessage => {
                MlsMessageBody::PublicMessage(Box::new(PublicMessage::decode(r)?))
            }
            WireFormat::PrivateMessage => {
                MlsMessageBody::PrivateMessage(Box::new(PrivateMessage::decode(r)?))
            }
            WireFormat::Welcome => MlsMessageBody::Welcome(Box::new(Welcome::decode(r)?)),
            WireFormat::GroupInfo => MlsMessageBody::GroupInfo(Box::new(GroupInfo::decode(r)?)),
            WireFormat::KeyPackage => MlsMessageBody::KeyPackage(Box::new(KeyPackage::decode(r)?)),
        };
        Ok(Self { version, body })
    }
}

/// Fast, zero-crypto **non-canonical routing prefix peek** for mobile NSE wakes:
/// extracts routing metadata (`wire_format`, `group_id`, `epoch`, `content_type`, `sender`,
/// `cipher_suite`) from the message prefix without decoding the remainder or rejecting trailing
/// bytes (callers MUST still pass the full wire message to `Group::process_message` or
/// `MlsMessage::from_bytes`, or use `peek_wire_header_exact` for canonical full-frame validation).
pub fn peek_wire_header(bytes: &[u8]) -> Result<WireHeader> {
    let mut r = Reader::new(bytes);
    let version = ProtocolVersion::decode(&mut r)?;
    let wire_format = WireFormat::decode(&mut r)?;
    match wire_format {
        WireFormat::PublicMessage => {
            let group_id = r.read_opaque()?;
            let epoch = r.read_u64()?;
            let sender = Sender::decode(&mut r)?;
            let _aad = r.read_opaque_slice()?;
            let content_type = ContentType::decode(&mut r)?;
            Ok(WireHeader {
                version,
                wire_format,
                group_id: Some(group_id),
                epoch: Some(epoch),
                content_type: Some(content_type),
                sender: Some(sender),
                cipher_suite: None,
            })
        }
        WireFormat::PrivateMessage => {
            let group_id = r.read_opaque()?;
            let epoch = r.read_u64()?;
            let content_type = ContentType::decode(&mut r)?;
            Ok(WireHeader {
                version,
                wire_format,
                group_id: Some(group_id),
                epoch: Some(epoch),
                content_type: Some(content_type),
                sender: None,
                cipher_suite: None,
            })
        }
        WireFormat::Welcome => {
            let cipher_suite = CipherSuite::decode(&mut r)?;
            Ok(WireHeader {
                version,
                wire_format,
                group_id: None,
                epoch: None,
                content_type: None,
                sender: None,
                cipher_suite: Some(cipher_suite),
            })
        }
        WireFormat::GroupInfo => {
            let _inner_ver = ProtocolVersion::decode(&mut r)?;
            let cipher_suite = CipherSuite::decode(&mut r)?;
            let group_id = r.read_opaque()?;
            let epoch = r.read_u64()?;
            Ok(WireHeader {
                version,
                wire_format,
                group_id: Some(group_id),
                epoch: Some(epoch),
                content_type: None,
                sender: None,
                cipher_suite: Some(cipher_suite),
            })
        }
        WireFormat::KeyPackage => {
            let _inner_ver = ProtocolVersion::decode(&mut r)?;
            let cipher_suite = CipherSuite::decode(&mut r)?;
            Ok(WireHeader {
                version,
                wire_format,
                group_id: None,
                epoch: None,
                content_type: None,
                sender: None,
                cipher_suite: Some(cipher_suite),
            })
        }
    }
}

/// Canonical wire header peek that validates the entire `MLSMessage` framing (rejecting trailing
/// bytes and malformed tails) before returning `WireHeader` (F-39).
pub fn peek_wire_header_exact(bytes: &[u8]) -> Result<WireHeader> {
    let _ = MlsMessage::from_bytes(bytes)?;
    peek_wire_header(bytes)
}
