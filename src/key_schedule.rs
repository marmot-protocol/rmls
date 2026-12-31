//! RFC 9420 §8 Epoch Key Schedule, PSK Secret Derivation, Transcript Hashes & Tags.

use crate::codec::{Encode, Writer};
use crate::crypto::{CryptoProvider, ct_eq, derive_secret, expand_with_label};
use crate::hpke;
use crate::types::{
    CipherSuite, ContentType, Error, GroupContext, PreSharedKeyId, Result, SecretArray,
    SecretBytes, Sender, WireFormat,
};

/// Runtime-retained MLS epoch secrets (RFC 9420 §9.2 forward secrecy):
/// `joiner_secret`, `welcome_secret`, `epoch_secret`, and `encryption_secret` are deleted
/// immediately after Welcome construction / `SecretTree` initialization and are NEVER stored
/// in live `Group` state or persisted in Snapshot v1!
#[derive(Clone)]
pub struct ActiveEpochSecrets {
    pub sender_data_secret: SecretBytes,
    pub exporter_secret: SecretBytes,
    pub epoch_authenticator: SecretBytes,
    pub external_secret: SecretBytes,
    pub confirmation_key: SecretBytes,
    pub membership_key: SecretBytes,
    pub resumption_psk: SecretBytes,
    pub init_secret: SecretBytes,
}

impl ActiveEpochSecrets {
    /// Derive the External Commit HPKE key pair from `external_secret` (RFC 9420 §8.3).
    pub fn external_key_pair<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
    ) -> Result<(SecretArray<32>, Vec<u8>)> {
        hpke::derive_key_pair::<P>(suite, self.external_secret.as_slice())
    }

    /// RFC 9420 §8.5 `MLS-Exporter(label, context, length)`.
    pub fn export_secret<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
        label: &[u8],
        context: &[u8],
        length: usize,
    ) -> Result<SecretBytes> {
        let derived = derive_secret::<P>(suite, self.exporter_secret.as_slice(), label)?;
        let ctx_hash = P::hash(suite, context);
        expand_with_label::<P>(suite, derived.as_slice(), b"exported", &ctx_hash, length)
    }
}

/// Ephemeral secrets derived during an MLS epoch transition (RFC 9420 §8).
/// Call `into_active_and_secret_tree` to consume & zeroize `joiner_secret`, `welcome_secret`,
/// `epoch_secret`, and `encryption_secret` before installing live group state!
#[derive(Clone)]
pub struct EpochSecrets {
    pub joiner_secret: SecretBytes,
    pub welcome_secret: SecretBytes,
    pub epoch_secret: SecretBytes,
    pub sender_data_secret: SecretBytes,
    pub encryption_secret: SecretBytes,
    pub exporter_secret: SecretBytes,
    pub epoch_authenticator: SecretBytes,
    pub external_secret: SecretBytes,
    pub confirmation_key: SecretBytes,
    pub membership_key: SecretBytes,
    pub resumption_psk: SecretBytes,
    pub init_secret: SecretBytes,
}

impl EpochSecrets {
    /// Derive `joiner_secret` and full `EpochSecrets` from `init_secret`, `commit_secret`,
    /// `psk_secret`, and the serialized new `GroupContext`.
    pub fn derive<P: CryptoProvider>(
        suite: CipherSuite,
        init_secret: &[u8],
        commit_secret: &[u8],
        psk_secret: &[u8],
        group_context_bytes: &[u8],
    ) -> Result<Self> {
        let nh = suite.hash_len();
        if init_secret.len() != nh || commit_secret.len() != nh || psk_secret.len() != nh {
            return Err(Error::InvalidKeyLength);
        }
        let intermediate = P::hkdf_extract(suite, init_secret, commit_secret);
        let joiner_secret = expand_with_label::<P>(
            suite,
            intermediate.as_slice(),
            b"joiner",
            group_context_bytes,
            nh,
        )?;
        Self::from_joiner_secret::<P>(suite, joiner_secret.as_slice(), psk_secret, group_context_bytes)
    }

    /// Derive full `EpochSecrets` from `joiner_secret`, `psk_secret`, and serialized `GroupContext`.
    pub fn from_joiner_secret<P: CryptoProvider>(
        suite: CipherSuite,
        joiner_secret: &[u8],
        psk_secret: &[u8],
        group_context_bytes: &[u8],
    ) -> Result<Self> {
        let nh = suite.hash_len();
        if joiner_secret.len() != nh || psk_secret.len() != nh {
            return Err(Error::InvalidKeyLength);
        }
        let member_secret = P::hkdf_extract(suite, joiner_secret, psk_secret);
        let welcome_secret = derive_secret::<P>(suite, member_secret.as_slice(), b"welcome")?;
        let epoch_secret = expand_with_label::<P>(
            suite,
            member_secret.as_slice(),
            b"epoch",
            group_context_bytes,
            nh,
        )?;
        Self::from_epoch_secret::<P>(
            suite,
            SecretBytes::from_slice(joiner_secret),
            welcome_secret,
            epoch_secret,
        )
    }

    /// Expand an `epoch_secret` into all RFC 9420 §8 derived secrets.
    pub fn from_epoch_secret<P: CryptoProvider>(
        suite: CipherSuite,
        joiner_secret: SecretBytes,
        welcome_secret: SecretBytes,
        epoch_secret: SecretBytes,
    ) -> Result<Self> {
        let es = epoch_secret.as_slice();
        Ok(Self {
            sender_data_secret: derive_secret::<P>(suite, es, b"sender data")?,
            encryption_secret: derive_secret::<P>(suite, es, b"encryption")?,
            exporter_secret: derive_secret::<P>(suite, es, b"exporter")?,
            epoch_authenticator: derive_secret::<P>(suite, es, b"authentication")?,
            external_secret: derive_secret::<P>(suite, es, b"external")?,
            confirmation_key: derive_secret::<P>(suite, es, b"confirm")?,
            membership_key: derive_secret::<P>(suite, es, b"membership")?,
            resumption_psk: derive_secret::<P>(suite, es, b"resumption")?,
            init_secret: derive_secret::<P>(suite, es, b"init")?,
            joiner_secret,
            welcome_secret,
            epoch_secret,
        })
    }

    /// Derive the Welcome AEAD `(key, nonce)` from `welcome_secret` (RFC 9420 §12.4.3.1).
    pub fn welcome_key_nonce<P: CryptoProvider>(
        suite: CipherSuite,
        welcome_secret: &[u8],
    ) -> Result<(SecretBytes, SecretArray<12>)> {
        let key = expand_with_label::<P>(
            suite,
            welcome_secret,
            b"key",
            &[],
            suite.aead_key_len(),
        )?;
        let nonce_bytes = expand_with_label::<P>(suite, welcome_secret, b"nonce", &[], 12)?;
        let nonce = SecretArray::<12>::from_slice(nonce_bytes.as_slice())?;
        Ok((key, nonce))
    }

    /// Derive the External Commit HPKE key pair from `external_secret` (RFC 9420 §8.3).
    pub fn external_key_pair<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
    ) -> Result<(SecretArray<32>, Vec<u8>)> {
        hpke::derive_key_pair::<P>(suite, self.external_secret.as_slice())
    }

    /// RFC 9420 §8.5 `MLS-Exporter(label, context, length)`.
    pub fn export_secret<P: CryptoProvider>(
        &self,
        suite: CipherSuite,
        label: &[u8],
        context: &[u8],
        length: usize,
    ) -> Result<SecretBytes> {
        let derived = derive_secret::<P>(suite, self.exporter_secret.as_slice(), label)?;
        let ctx_hash = P::hash(suite, context);
        expand_with_label::<P>(suite, derived.as_slice(), b"exported", &ctx_hash, length)
    }

    /// RFC 9420 §9.2 forward-secrecy handoff: consumes `self`, moves `encryption_secret` into a
    /// fresh `SecretTree`, drops & zeroizes `joiner_secret`, `welcome_secret`, and `epoch_secret`,
    /// and returns `(ActiveEpochSecrets, SecretTree)`.
    pub fn into_active_and_secret_tree(
        self,
        suite: CipherSuite,
        n_leaves: u32,
        limits: crate::secret_tree::RatchetLimits,
    ) -> Result<(ActiveEpochSecrets, crate::secret_tree::SecretTree)> {
        let Self {
            joiner_secret: _drop_joiner,
            welcome_secret: _drop_welcome,
            epoch_secret: _drop_epoch,
            sender_data_secret,
            encryption_secret,
            exporter_secret,
            epoch_authenticator,
            external_secret,
            confirmation_key,
            membership_key,
            resumption_psk,
            init_secret,
        } = self;
        let secret_tree = crate::secret_tree::SecretTree::new(suite, encryption_secret, n_leaves, limits)?;
        let active = ActiveEpochSecrets {
            sender_data_secret,
            exporter_secret,
            epoch_authenticator,
            external_secret,
            confirmation_key,
            membership_key,
            resumption_psk,
            init_secret,
        };
        Ok((active, secret_tree))
    }
}

/// RFC 9420 §8.4 PSK secret derivation across `(PreSharedKeyID, psk_bytes)` pairs.
pub fn compute_psk_secret<P: CryptoProvider>(
    suite: CipherSuite,
    psks: &[(PreSharedKeyId, SecretBytes)],
) -> Result<SecretBytes> {
    let nh = suite.hash_len();
    let zero = vec![0u8; nh];
    let mut psk_secret = SecretBytes::zeroed(nh);
    let count = u16::try_from(psks.len()).map_err(|_| Error::LimitExceeded)?;
    for (idx, (id, psk_val)) in psks.iter().enumerate() {
        let psk_extracted = P::hkdf_extract(suite, &zero, psk_val.as_slice());
        let mut label_w = Writer::new();
        id.encode(&mut label_w)?;
        label_w.write_u16(idx as u16);
        label_w.write_u16(count);
        let psk_input = expand_with_label::<P>(
            suite,
            psk_extracted.as_slice(),
            b"derived psk",
            label_w.as_slice(),
            nh,
        )?;
        psk_secret = P::hkdf_extract(suite, psk_input.as_slice(), psk_secret.as_slice());
    }
    Ok(psk_secret)
}

/// RFC 9420 §8.2 `ConfirmedTranscriptHashInput` -> `confirmed_transcript_hash`.
#[allow(clippy::too_many_arguments)]
pub fn compute_confirmed_transcript_hash<P: CryptoProvider>(
    suite: CipherSuite,
    interim_transcript_hash: &[u8],
    wire_format: WireFormat,
    group_id: &[u8],
    epoch: u64,
    sender: &Sender,
    authenticated_data: &[u8],
    content_type: ContentType,
    commit_bytes: &[u8],
    signature: &[u8],
) -> Result<Vec<u8>> {
    let mut w = Writer::new();
    w.write_bytes(interim_transcript_hash);
    wire_format.encode(&mut w)?;
    w.write_opaque(group_id)?;
    w.write_u64(epoch);
    sender.encode(&mut w)?;
    w.write_opaque(authenticated_data)?;
    content_type.encode(&mut w)?;
    w.write_bytes(commit_bytes);
    w.write_opaque(signature)?;
    Ok(P::hash(suite, w.as_slice()))
}

/// RFC 9420 §8.2 `ConfirmedTranscriptHashInput` from pre-encoded `FramedContent` bytes + signature.
pub fn compute_confirmed_transcript_hash_raw<P: CryptoProvider>(
    suite: CipherSuite,
    interim_transcript_hash: &[u8],
    wire_format: WireFormat,
    framed_content_bytes: &[u8],
    signature: &[u8],
) -> Result<Vec<u8>> {
    let mut w = Writer::new();
    w.write_bytes(interim_transcript_hash);
    wire_format.encode(&mut w)?;
    w.write_bytes(framed_content_bytes);
    w.write_opaque(signature)?;
    Ok(P::hash(suite, w.as_slice()))
}

/// RFC 9420 §8.2 `InterimTranscriptHashInput` -> `interim_transcript_hash`.
pub fn compute_interim_transcript_hash<P: CryptoProvider>(
    suite: CipherSuite,
    confirmed_transcript_hash: &[u8],
    confirmation_tag: &[u8],
) -> Result<Vec<u8>> {
    let mut w = Writer::with_capacity(confirmed_transcript_hash.len() + confirmation_tag.len() + 4);
    w.write_bytes(confirmed_transcript_hash);
    w.write_opaque(confirmation_tag)?;
    Ok(P::hash(suite, w.as_slice()))
}

/// RFC 9420 §6.1 `confirmation_tag = MAC(confirmation_key, confirmed_transcript_hash)`.
pub fn compute_confirmation_tag<P: CryptoProvider>(
    suite: CipherSuite,
    confirmation_key: &[u8],
    confirmed_transcript_hash: &[u8],
) -> Result<Vec<u8>> {
    P::hmac(suite, confirmation_key, confirmed_transcript_hash)
}

/// Constant-time verification of `confirmation_tag`.
pub fn verify_confirmation_tag<P: CryptoProvider>(
    suite: CipherSuite,
    confirmation_key: &[u8],
    confirmed_transcript_hash: &[u8],
    expected_tag: &[u8],
) -> Result<()> {
    let computed = compute_confirmation_tag::<P>(suite, confirmation_key, confirmed_transcript_hash)?;
    if ct_eq(&computed, expected_tag) {
        Ok(())
    } else {
        Err(Error::InvalidMac)
    }
}

/// RFC 9420 §6.2 `AuthenticatedContentTBM` -> `membership_tag`.
pub fn compute_membership_tag<P: CryptoProvider>(
    suite: CipherSuite,
    membership_key: &[u8],
    tbs_bytes: &[u8],
    auth_bytes: &[u8],
) -> Result<Vec<u8>> {
    let mut tbm = Vec::with_capacity(tbs_bytes.len() + auth_bytes.len());
    tbm.extend_from_slice(tbs_bytes);
    tbm.extend_from_slice(auth_bytes);
    P::hmac(suite, membership_key, &tbm)
}

/// Constant-time verification of `membership_tag`.
pub fn verify_membership_tag<P: CryptoProvider>(
    suite: CipherSuite,
    membership_key: &[u8],
    tbs_bytes: &[u8],
    auth_bytes: &[u8],
    expected_tag: &[u8],
) -> Result<()> {
    let computed = compute_membership_tag::<P>(suite, membership_key, tbs_bytes, auth_bytes)?;
    if ct_eq(&computed, expected_tag) {
        Ok(())
    } else {
        Err(Error::InvalidMac)
    }
}

/// Helper to encode a `GroupContext` for key schedule derivations.
pub fn encode_group_context(ctx: &GroupContext) -> Result<Vec<u8>> {
    ctx.to_bytes()
}
