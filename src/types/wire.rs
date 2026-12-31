//! RFC 9420 compound wire structures (`LeafNode`, `ParentNode`, `KeyPackage`, `GroupContext`,
//! `GroupInfo`, `UpdatePath`, `PreSharedKeyId`, `GroupSecrets`, `Welcome`, `RequiredCapabilities`,
//! `ExternalSender`).

use crate::codec::{Decode, Encode, Reader, RedactedBytes, Writer};
use crate::types::{
    Capabilities, CipherSuite, Credential, Error, Extension, Lifetime, MAX_CAPABILITIES,
    MAX_EXTENSIONS, MAX_PSKS, MAX_TREE_NODES, MAX_UNMERGED_LEAVES, ProtocolVersion, Result,
    SecretBytes,
};

#[derive(Clone, PartialEq, Eq)]
pub enum LeafNodeSource {
    KeyPackage(Lifetime),
    Update,
    Commit(Vec<u8>),
}

impl LeafNodeSource {
    pub const fn tag(&self) -> u8 {
        match self {
            Self::KeyPackage(_) => 1,
            Self::Update => 2,
            Self::Commit(_) => 3,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct LeafNode {
    pub encryption_key: Vec<u8>,
    pub signature_key: Vec<u8>,
    pub credential: Credential,
    pub capabilities: Capabilities,
    pub leaf_node_source: LeafNodeSource,
    pub extensions: Vec<Extension>,
    pub signature: Vec<u8>,
}

impl LeafNode {
    pub fn encode_tbs(&self, group_id: Option<&[u8]>, leaf_index: Option<u32>) -> Result<Vec<u8>> {
        let mut w = Writer::new();
        self.encode_unsigned(&mut w)?;
        match self.leaf_node_source {
            LeafNodeSource::KeyPackage(_) => {}
            LeafNodeSource::Update | LeafNodeSource::Commit(_) => {
                let gid = group_id.ok_or(Error::InvalidLeafNode)?;
                let idx = leaf_index.ok_or(Error::InvalidLeafNode)?;
                w.write_opaque(gid)?;
                w.write_u32(idx);
            }
        }
        Ok(w.into_bytes())
    }

    pub fn encode_unsigned(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.encryption_key)?;
        w.write_opaque(&self.signature_key)?;
        self.credential.encode(w)?;
        self.capabilities.encode(w)?;
        w.write_u8(self.leaf_node_source.tag());
        match &self.leaf_node_source {
            LeafNodeSource::KeyPackage(lt) => lt.encode(w)?,
            LeafNodeSource::Update => {}
            LeafNodeSource::Commit(parent_hash) => w.write_opaque(parent_hash)?,
        }
        w.write_vec(&self.extensions)
    }
}

impl Encode for LeafNode {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        self.encode_unsigned(w)?;
        w.write_opaque(&self.signature)
    }
}

impl Decode for LeafNode {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let encryption_key = r.read_opaque()?;
        let signature_key = r.read_opaque()?;
        let credential = Credential::decode(r)?;
        let capabilities = Capabilities::decode(r)?;
        let leaf_node_source = match r.read_u8()? {
            1 => LeafNodeSource::KeyPackage(Lifetime::decode(r)?),
            2 => LeafNodeSource::Update,
            3 => LeafNodeSource::Commit(r.read_opaque()?),
            other => return Err(Error::UnsupportedLeafNodeSource(other)),
        };
        let extensions = r.read_vec(MAX_EXTENSIONS)?;
        let signature = r.read_opaque()?;
        Ok(Self {
            encryption_key,
            signature_key,
            credential,
            capabilities,
            leaf_node_source,
            extensions,
            signature,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct ParentNode {
    pub encryption_key: Vec<u8>,
    pub parent_hash: Vec<u8>,
    pub unmerged_leaves: Vec<u32>,
}

impl Encode for ParentNode {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.encryption_key)?;
        w.write_opaque(&self.parent_hash)?;
        w.write_u32_vec(&self.unmerged_leaves)
    }
}

impl Decode for ParentNode {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let encryption_key = r.read_opaque()?;
        let parent_hash = r.read_opaque()?;
        let unmerged_leaves = r.read_u32_vec(MAX_UNMERGED_LEAVES)?;
        // RFC 9420 §7.1: unmerged_leaves MUST be strictly increasing.
        if unmerged_leaves.windows(2).any(|w| w[1] <= w[0]) {
            return Err(Error::InvalidUnmergedLeaves);
        }
        Ok(Self {
            encryption_key,
            parent_hash,
            unmerged_leaves,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Node {
    Leaf(LeafNode),
    Parent(ParentNode),
}

impl Encode for Node {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        match self {
            Self::Leaf(l) => {
                w.write_u8(1);
                l.encode(w)
            }
            Self::Parent(p) => {
                w.write_u8(2);
                p.encode(w)
            }
        }
    }
}

impl Decode for Node {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        match r.read_u8()? {
            1 => Ok(Self::Leaf(LeafNode::decode(r)?)),
            2 => Ok(Self::Parent(ParentNode::decode(r)?)),
            _ => Err(Error::InvalidLeafNode),
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct KeyPackage {
    pub version: ProtocolVersion,
    pub cipher_suite: CipherSuite,
    pub init_key: Vec<u8>,
    pub leaf_node: LeafNode,
    pub extensions: Vec<Extension>,
    pub signature: Vec<u8>,
}

impl KeyPackage {
    pub fn encode_tbs(&self) -> Result<Vec<u8>> {
        let mut w = Writer::new();
        self.version.encode(&mut w)?;
        self.cipher_suite.encode(&mut w)?;
        w.write_opaque(&self.init_key)?;
        self.leaf_node.encode(&mut w)?;
        w.write_vec(&self.extensions)?;
        Ok(w.into_bytes())
    }
}

impl Encode for KeyPackage {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        self.version.encode(w)?;
        self.cipher_suite.encode(w)?;
        w.write_opaque(&self.init_key)?;
        self.leaf_node.encode(w)?;
        w.write_vec(&self.extensions)?;
        w.write_opaque(&self.signature)
    }
}

impl Decode for KeyPackage {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            version: ProtocolVersion::decode(r)?,
            cipher_suite: CipherSuite::decode(r)?,
            init_key: r.read_opaque()?,
            leaf_node: LeafNode::decode(r)?,
            extensions: r.read_vec(MAX_EXTENSIONS)?,
            signature: r.read_opaque()?,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct GroupContext {
    pub version: ProtocolVersion,
    pub cipher_suite: CipherSuite,
    pub group_id: Vec<u8>,
    pub epoch: u64,
    pub tree_hash: Vec<u8>,
    pub confirmed_transcript_hash: Vec<u8>,
    pub extensions: Vec<Extension>,
}

impl Encode for GroupContext {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        self.version.encode(w)?;
        self.cipher_suite.encode(w)?;
        w.write_opaque(&self.group_id)?;
        w.write_u64(self.epoch);
        w.write_opaque(&self.tree_hash)?;
        w.write_opaque(&self.confirmed_transcript_hash)?;
        w.write_vec(&self.extensions)
    }
}

impl Decode for GroupContext {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            version: ProtocolVersion::decode(r)?,
            cipher_suite: CipherSuite::decode(r)?,
            group_id: r.read_opaque()?,
            epoch: r.read_u64()?,
            tree_hash: r.read_opaque()?,
            confirmed_transcript_hash: r.read_opaque()?,
            extensions: r.read_vec(MAX_EXTENSIONS)?,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct GroupInfo {
    pub group_context: GroupContext,
    pub extensions: Vec<Extension>,
    pub confirmation_tag: Vec<u8>,
    pub signer: u32,
    pub signature: Vec<u8>,
}

impl GroupInfo {
    pub fn encode_tbs(&self) -> Result<Vec<u8>> {
        let mut w = Writer::new();
        self.group_context.encode(&mut w)?;
        w.write_vec(&self.extensions)?;
        w.write_opaque(&self.confirmation_tag)?;
        w.write_u32(self.signer);
        Ok(w.into_bytes())
    }
}

impl Encode for GroupInfo {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        self.group_context.encode(w)?;
        w.write_vec(&self.extensions)?;
        w.write_opaque(&self.confirmation_tag)?;
        w.write_u32(self.signer);
        w.write_opaque(&self.signature)
    }
}

impl Decode for GroupInfo {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        if r.remaining() > crate::tree::MAX_TREE_WIRE_BYTES {
            return Err(Error::LimitExceeded);
        }
        let group_context = GroupContext::decode(r)?;
        // Permit up to MAX_TREE_WIRE_BYTES (64 MiB) so a 4,096-leaf PQ ratchet_tree extension
        // fits cleanly inside an in-band GroupInfo / Welcome (F-13).
        let mut ext_sub = r.read_sub_reader_bounded(crate::tree::MAX_TREE_WIRE_BYTES)?;
        let mut extensions = Vec::new();
        while !ext_sub.is_empty() {
            if extensions.len() >= MAX_EXTENSIONS {
                return Err(Error::LimitExceeded);
            }
            let extension_type = ext_sub.read_u16()?;
            let extension_data = if extension_type == Extension::RATCHET_TREE {
                ext_sub.read_opaque_bounded(crate::tree::MAX_TREE_WIRE_BYTES)?
            } else {
                ext_sub.read_opaque()?
            };
            extensions.push(Extension {
                extension_type,
                extension_data,
            });
        }
        Ok(Self {
            group_context,
            extensions,
            confirmation_tag: r.read_opaque()?,
            signer: r.read_u32()?,
            signature: r.read_opaque()?,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct HpkeCiphertext {
    pub kem_output: Vec<u8>,
    pub ciphertext: Vec<u8>,
}

impl Encode for HpkeCiphertext {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.kem_output)?;
        w.write_opaque(&self.ciphertext)
    }
}

impl Decode for HpkeCiphertext {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            kem_output: r.read_opaque()?,
            ciphertext: r.read_opaque()?,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct UpdatePathNode {
    pub encryption_key: Vec<u8>,
    pub encrypted_path_secret: Vec<HpkeCiphertext>,
}

impl Encode for UpdatePathNode {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.encryption_key)?;
        w.write_vec(&self.encrypted_path_secret)
    }
}

impl Decode for UpdatePathNode {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            encryption_key: r.read_opaque()?,
            encrypted_path_secret: r.read_vec(MAX_TREE_NODES)?,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpdatePath {
    pub leaf_node: LeafNode,
    pub nodes: Vec<UpdatePathNode>,
}

impl Encode for UpdatePath {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        self.leaf_node.encode(w)?;
        w.write_vec(&self.nodes)
    }
}

impl Decode for UpdatePath {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            leaf_node: LeafNode::decode(r)?,
            nodes: r.read_vec(64)?,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ResumptionPskUsage {
    Application = 1,
    Reinit = 2,
    Branch = 3,
}

impl ResumptionPskUsage {
    pub const fn from_u8(v: u8) -> Result<Self> {
        match v {
            1 => Ok(Self::Application),
            2 => Ok(Self::Reinit),
            3 => Ok(Self::Branch),
            _ => Err(Error::UnsupportedResumptionUsage(v)),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Psk {
    External(Vec<u8>),
    Resumption {
        usage: ResumptionPskUsage,
        psk_group_id: Vec<u8>,
        psk_epoch: u64,
    },
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct PreSharedKeyId {
    pub psk: Psk,
    pub psk_nonce: Vec<u8>,
}

impl Encode for PreSharedKeyId {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        match &self.psk {
            Psk::External(id) => {
                w.write_u8(1);
                w.write_opaque(id)?;
            }
            Psk::Resumption {
                usage,
                psk_group_id,
                psk_epoch,
            } => {
                w.write_u8(2);
                w.write_u8(*usage as u8);
                w.write_opaque(psk_group_id)?;
                w.write_u64(*psk_epoch);
            }
        }
        w.write_opaque(&self.psk_nonce)
    }
}

impl Decode for PreSharedKeyId {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let psk = match r.read_u8()? {
            1 => Psk::External(r.read_opaque()?),
            2 => Psk::Resumption {
                usage: ResumptionPskUsage::from_u8(r.read_u8()?)?,
                psk_group_id: r.read_opaque()?,
                psk_epoch: r.read_u64()?,
            },
            other => return Err(Error::UnsupportedPskType(other)),
        };
        let psk_nonce = r.read_opaque()?;
        Ok(Self { psk, psk_nonce })
    }
}

/// Welcome `GroupSecrets` holding zeroized `SecretBytes` for `joiner_secret` and `path_secret`.
#[derive(Debug, Clone)]
pub struct GroupSecrets {
    pub joiner_secret: SecretBytes,
    pub path_secret: Option<SecretBytes>,
    pub psks: Vec<PreSharedKeyId>,
}

impl GroupSecrets {
    /// Encode `GroupSecrets` into an exact-capacity zeroizing `SecretBytes` buffer
    /// (zero secret-bearing heap reallocations, F-33).
    pub fn to_secret_bytes(&self) -> Result<SecretBytes> {
        let mut psks_w = Writer::new();
        psks_w.write_vec(&self.psks)?;
        let psks_encoded = psks_w.into_bytes();
        let exact_len = crate::codec::opaque_wire_len(self.joiner_secret.len())
            + 1
            + self
                .path_secret
                .as_ref()
                .map_or(0, |ps| crate::codec::opaque_wire_len(ps.len()))
            + psks_encoded.len();
        let mut sw = crate::codec::SecretWriter::with_capacity(exact_len);
        let w = sw.writer();
        w.write_opaque(self.joiner_secret.as_slice())?;
        w.write_option(&self.path_secret, |ps, w2| w2.write_opaque(ps.as_slice()))?;
        w.write_bytes(&psks_encoded);
        debug_assert_eq!(sw.len(), exact_len);
        Ok(sw.into_secret_bytes())
    }
}

impl Encode for GroupSecrets {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(self.joiner_secret.as_slice())?;
        w.write_option(&self.path_secret, |ps, w2| w2.write_opaque(ps.as_slice()))?;
        w.write_vec(&self.psks)
    }
}

impl Decode for GroupSecrets {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        let joiner_secret = SecretBytes::new(r.read_opaque()?);
        let path_secret = r.read_option(|sr| Ok(SecretBytes::new(sr.read_opaque()?)))?;
        let psks = r.read_vec(MAX_PSKS)?;
        Ok(Self {
            joiner_secret,
            path_secret,
            psks,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct EncryptedGroupSecrets {
    pub new_member: Vec<u8>,
    pub encrypted_group_secrets: HpkeCiphertext,
}

impl Encode for EncryptedGroupSecrets {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.new_member)?;
        self.encrypted_group_secrets.encode(w)
    }
}

impl Decode for EncryptedGroupSecrets {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            new_member: r.read_opaque()?,
            encrypted_group_secrets: HpkeCiphertext::decode(r)?,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct Welcome {
    pub cipher_suite: CipherSuite,
    pub secrets: Vec<EncryptedGroupSecrets>,
    pub encrypted_group_info: Vec<u8>,
}

impl Encode for Welcome {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        self.cipher_suite.encode(w)?;
        w.write_vec(&self.secrets)?;
        w.write_opaque(&self.encrypted_group_info)
    }
}

impl Decode for Welcome {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        if r.remaining() > crate::tree::MAX_TREE_WIRE_BYTES {
            return Err(Error::LimitExceeded);
        }
        let cipher_suite = CipherSuite::decode(r)?;
        // Permit up to MAX_TREE_WIRE_BYTES (64 MiB) for large PQ batch Welcomes & in-band trees (F-13).
        let mut sec_sub = r.read_sub_reader_bounded(crate::tree::MAX_TREE_WIRE_BYTES)?;
        let mut secrets = Vec::new();
        while !sec_sub.is_empty() {
            if secrets.len() >= MAX_TREE_NODES {
                return Err(Error::LimitExceeded);
            }
            secrets.push(EncryptedGroupSecrets::decode(&mut sec_sub)?);
        }
        let encrypted_group_info = r.read_opaque_bounded(crate::tree::MAX_TREE_WIRE_BYTES)?;
        Ok(Self {
            cipher_suite,
            secrets,
            encrypted_group_info,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequiredCapabilities {
    pub extension_types: Vec<u16>,
    pub proposal_types: Vec<u16>,
    pub credential_types: Vec<u16>,
}

impl Encode for RequiredCapabilities {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_u16_vec(&self.extension_types)?;
        w.write_u16_vec(&self.proposal_types)?;
        w.write_u16_vec(&self.credential_types)
    }
}

impl Decode for RequiredCapabilities {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            extension_types: r.read_u16_vec(MAX_CAPABILITIES)?,
            proposal_types: r.read_u16_vec(MAX_CAPABILITIES)?,
            credential_types: r.read_u16_vec(MAX_CAPABILITIES)?,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct ExternalSender {
    pub signature_key: Vec<u8>,
    pub credential: Credential,
}

impl Encode for ExternalSender {
    fn encode(&self, w: &mut Writer) -> Result<()> {
        w.write_opaque(&self.signature_key)?;
        self.credential.encode(w)
    }
}

impl Decode for ExternalSender {
    fn decode(r: &mut Reader<'_>) -> Result<Self> {
        Ok(Self {
            signature_key: r.read_opaque()?,
            credential: Credential::decode(r)?,
        })
    }
}

// --- Redacted Debug implementations (#38) ---

impl core::fmt::Debug for LeafNodeSource {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::KeyPackage(lt) => f.debug_tuple("KeyPackage").field(lt).finish(),
            Self::Update => f.write_str("Update"),
            Self::Commit(ph) => f.debug_tuple("Commit").field(&RedactedBytes(ph.len())).finish(),
        }
    }
}

impl core::fmt::Debug for ParentNode {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ParentNode")
            .field("encryption_key", &RedactedBytes(self.encryption_key.len()))
            .field("parent_hash", &RedactedBytes(self.parent_hash.len()))
            .field("unmerged_leaves", &self.unmerged_leaves)
            .finish()
    }
}

impl core::fmt::Debug for HpkeCiphertext {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("HpkeCiphertext")
            .field("kem_output", &RedactedBytes(self.kem_output.len()))
            .field("ciphertext", &RedactedBytes(self.ciphertext.len()))
            .finish()
    }
}

impl core::fmt::Debug for UpdatePathNode {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("UpdatePathNode")
            .field("encryption_key", &RedactedBytes(self.encryption_key.len()))
            .field("encrypted_path_secret_len", &self.encrypted_path_secret.len())
            .finish()
    }
}

impl core::fmt::Debug for EncryptedGroupSecrets {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("EncryptedGroupSecrets")
            .field("new_member", &RedactedBytes(self.new_member.len()))
            .field("encrypted_group_secrets", &self.encrypted_group_secrets)
            .finish()
    }
}

impl core::fmt::Debug for super::WireHeader {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WireHeader")
            .field("version", &self.version)
            .field("wire_format", &self.wire_format)
            .field("group_id", &self.group_id.as_ref().map(|g| RedactedBytes(g.len())))
            .field("epoch", &self.epoch.map(|_| "<REDACTED>"))
            .field("content_type", &self.content_type)
            .field("sender", &self.sender)
            .field("cipher_suite", &self.cipher_suite)
            .finish()
    }
}

impl core::fmt::Debug for Credential {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Basic(b) => f.debug_tuple("Basic").field(&RedactedBytes(b.len())).finish(),
            Self::X509(certs) => f
                .debug_struct("X509")
                .field("certs_len", &certs.len())
                .field("certs", &"<REDACTED>")
                .finish(),
            Self::PrivateUse { credential_type, data } => f
                .debug_struct("PrivateUse")
                .field("credential_type", credential_type)
                .field("data", &RedactedBytes(data.len()))
                .finish(),
        }
    }
}

impl core::fmt::Debug for Extension {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Extension")
            .field("extension_type", &self.extension_type)
            .field("extension_data", &RedactedBytes(self.extension_data.len()))
            .finish()
    }
}

impl core::fmt::Debug for LeafNode {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("LeafNode")
            .field("encryption_key", &RedactedBytes(self.encryption_key.len()))
            .field("signature_key", &RedactedBytes(self.signature_key.len()))
            .field("credential", &self.credential)
            .field("capabilities", &self.capabilities)
            .field("leaf_node_source_tag", &self.leaf_node_source.tag())
            .field("extensions_len", &self.extensions.len())
            .field("signature", &RedactedBytes(self.signature.len()))
            .finish()
    }
}

impl core::fmt::Debug for KeyPackage {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("KeyPackage")
            .field("version", &self.version)
            .field("cipher_suite", &self.cipher_suite)
            .field("init_key", &RedactedBytes(self.init_key.len()))
            .field("leaf_node", &self.leaf_node)
            .field("extensions_len", &self.extensions.len())
            .field("signature", &RedactedBytes(self.signature.len()))
            .finish()
    }
}

impl core::fmt::Debug for GroupContext {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("GroupContext")
            .field("version", &self.version)
            .field("cipher_suite", &self.cipher_suite)
            .field("group_id", &RedactedBytes(self.group_id.len()))
            .field("epoch", &"<REDACTED>")
            .field("tree_hash", &RedactedBytes(self.tree_hash.len()))
            .field("confirmed_transcript_hash", &RedactedBytes(self.confirmed_transcript_hash.len()))
            .field("extensions_len", &self.extensions.len())
            .finish()
    }
}

impl core::fmt::Debug for GroupInfo {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("GroupInfo")
            .field("group_context", &self.group_context)
            .field("extensions_len", &self.extensions.len())
            .field("confirmation_tag", &RedactedBytes(self.confirmation_tag.len()))
            .field("signer", &self.signer)
            .field("signature", &RedactedBytes(self.signature.len()))
            .finish()
    }
}

impl core::fmt::Debug for Psk {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::External(id) => f.debug_tuple("External").field(&RedactedBytes(id.len())).finish(),
            Self::Resumption { usage, psk_group_id, .. } => f
                .debug_struct("Resumption")
                .field("usage", usage)
                .field("psk_group_id", &RedactedBytes(psk_group_id.len()))
                .field("psk_epoch", &"<REDACTED>")
                .finish(),
        }
    }
}

impl core::fmt::Debug for PreSharedKeyId {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PreSharedKeyId")
            .field("psk", &self.psk)
            .field("psk_nonce", &RedactedBytes(self.psk_nonce.len()))
            .finish()
    }
}

impl core::fmt::Debug for Welcome {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Welcome")
            .field("cipher_suite", &self.cipher_suite)
            .field("secrets_len", &self.secrets.len())
            .field("encrypted_group_info", &RedactedBytes(self.encrypted_group_info.len()))
            .finish()
    }
}

impl core::fmt::Debug for ExternalSender {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ExternalSender")
            .field("signature_key", &RedactedBytes(self.signature_key.len()))
            .field("credential", &self.credential)
            .finish()
    }
}
