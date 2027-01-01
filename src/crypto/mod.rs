//! Static-dispatch `CryptoProvider` trait and dual backends:
//! - `RustCryptoProvider` (default): pure audited RustCrypto + Dalek, zero C dependencies.
//! - `LibcruxPqProvider` (`--features libcrux-pq`): `libcrux-ml-kem` behind the exact same trait.

mod providers;
#[cfg(feature = "libcrux-pq")]
pub use providers::LibcruxPqProvider;
pub use providers::RustCryptoProvider;

use aes_gcm::{
    Aes128Gcm,
    aead::{Aead, KeyInit, Payload},
};
use chacha20poly1305::ChaCha20Poly1305;
use ed25519_dalek::{Signature as EdSignature, Signer as _, SigningKey as EdSigningKey, VerifyingKey as EdVerifyingKey};
use hmac::{Hmac, Mac};
use ml_dsa::{Keypair as _, MlDsa44, Signature as MlDsaSig, SigningKey as MlDsaSk, VerifyingKey as MlDsaVk};
use rand_core::CryptoRng;
use sha2::{Digest as _, Sha256, Sha384};
use sha3::Sha3_256;
use shake::{ExtendableOutput as _, Shake256, Update as _, XofReader as _};
use subtle::ConstantTimeEq as _;
use x25519_dalek::{PublicKey as X25519Pk, StaticSecret as X25519Sk};
use zeroize::Zeroize as _;

use crate::codec::Writer;
use crate::types::{CipherSuite, Error, Result, SecretArray, SecretBytes};

/// X25519 small-order points (RFC 7748 / curve25519 cofactor check).
const X25519_SMALL_ORDER: [[u8; 32]; 7] = [
    [0u8; 32],
    [
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0,
    ],
    [
        0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4,
        0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16, 0x5f, 0x49,
        0xb8, 0x00,
    ],
    [
        0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24, 0xb1, 0xd0, 0xb1, 0x55, 0x9c, 0x83, 0xef,
        0x5b, 0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86, 0xd8, 0x22, 0x4e, 0xdd, 0xd0, 0x9f,
        0x11, 0x57,
    ],
    [
        0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x7f,
    ],
    [
        0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x7f,
    ],
    [
        0xee, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x7f,
    ],
];

/// Constant-time equality comparison for secrets, MACs, and tags.
#[inline]
pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && bool::from(a.ct_eq(b))
}

/// Constant-time check that every byte in `bytes` is `0x00` (branchless OR-fold + `subtle`).
#[inline]
pub fn ct_is_zero(bytes: &[u8]) -> bool {
    let mut acc = 0u8;
    for &b in bytes {
        acc |= b;
    }
    bool::from(acc.ct_eq(&0u8))
}

/// Validate an X25519 public key rejects known small-order points.
pub fn validate_x25519_pk(pk: &[u8; 32]) -> Result<()> {
    let mut masked = *pk;
    masked[31] &= 0x7f;
    for bad in &X25519_SMALL_ORDER {
        if ct_eq(&masked, bad) {
            return Err(Error::InvalidPublicKey);
        }
    }
    Ok(())
}

/// Tiny static-dispatch cryptographic provider trait (~12 primitives).
pub trait CryptoProvider: Send + Sync + 'static {
    /// Whether this provider uses the standard Ed25519 / ML-DSA-44 signing implementation
    /// (allowing `Group` to reuse a pre-expanded `ExpandedSigKey` without re-expanding `sig_seed`).
    /// Defaults to `false` so custom/mock providers are never bypassed; bundled standard providers
    /// opt in explicitly.
    const USES_STANDARD_SIG: bool = false;

    fn hash(suite: CipherSuite, data: &[u8]) -> Vec<u8>;
    fn hmac(suite: CipherSuite, key: &[u8], data: &[u8]) -> Result<Vec<u8>>;
    /// Zero-copy streaming HMAC-SHA256 over disjoint slices (used for Snapshot MAC).
    fn hmac_sha256_chunks(key: &[u8], chunks: &[&[u8]]) -> Result<[u8; 32]> {
        hmac_sha256_chunks(key, chunks)
    }
    fn hkdf_extract(suite: CipherSuite, salt: &[u8], ikm: &[u8]) -> SecretBytes;
    fn hkdf_expand(suite: CipherSuite, prk: &[u8], info: &[u8], out_len: usize)
    -> Result<SecretBytes>;
    fn aead_seal(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        plaintext: &[u8],
    ) -> Result<Vec<u8>>;
    fn aead_open(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        ciphertext: &[u8],
    ) -> Result<Vec<u8>>;
    fn x25519_public(sk: &[u8; 32]) -> [u8; 32];
    fn x25519_dh(sk: &[u8; 32], pk: &[u8; 32]) -> Result<SecretArray<32>>;
    fn mlkem768_pk_from_seed(seed64: &[u8; 64]) -> Vec<u8>;
    fn mlkem768_validate_pk(ek: &[u8]) -> Result<()>;
    fn mlkem768_encaps(ek: &[u8], seed32: &[u8; 32]) -> Result<(Vec<u8>, SecretArray<32>)>;
    fn mlkem768_decaps(seed64: &[u8; 64], ct: &[u8]) -> Result<SecretArray<32>>;
    fn sig_public_key(suite: CipherSuite, seed32: &[u8; 32]) -> Vec<u8>;
    fn validate_sig_key(suite: CipherSuite, pk: &[u8]) -> Result<()>;
    fn sign_raw(
        suite: CipherSuite,
        seed32: &[u8; 32],
        msg: &[u8],
        rng: &mut impl CryptoRng,
    ) -> Result<Vec<u8>>;
    fn verify_raw(suite: CipherSuite, pk: &[u8], msg: &[u8], sig: &[u8]) -> Result<()>;
}

/// Pre-expanded signing key (`Ed25519` or `ML-DSA-44`) kept in memory per `Group` to avoid
/// re-expanding the ML-DSA-44 4×4 matrix on every signature. Both inner types implement
/// `ZeroizeOnDrop`; never serialized into snapshots.
pub enum ExpandedSigKey {
    Ed25519(Box<EdSigningKey>),
    MlDsa44(Box<MlDsaSk<MlDsa44>>),
}

impl ExpandedSigKey {
    #[inline(never)]
    pub fn from_seed(suite: CipherSuite, seed32: &[u8; 32]) -> Self {
        if suite.is_mldsa44() {
            Self::MlDsa44(Box::new(MlDsaSk::<MlDsa44>::from_seed(seed32.into())))
        } else {
            Self::Ed25519(Box::new(EdSigningKey::from_bytes(seed32)))
        }
    }

    #[inline(never)]
    pub fn sign_raw(&self, msg: &[u8], rng: &mut impl CryptoRng) -> Result<Vec<u8>> {
        match self {
            Self::Ed25519(sk) => Ok(sk.sign(msg).to_bytes().to_vec()),
            Self::MlDsa44(sk) => {
                // FIPS 204 Algorithm 2 pure ML-DSA with empty context via fallible sign_randomized (F-34).
                let sig = sk
                    .expanded_key()
                    .sign_randomized(msg, &[], rng)
                    .map_err(|_| Error::CryptoError)?;
                Ok(sig.encode().to_vec())
            }
        }
    }
}

#[inline]
fn write_varint_stack(buf: &mut [u8], pos: &mut usize, val: usize) {
    if val < 64 {
        buf[*pos] = val as u8;
        *pos += 1;
    } else if val < 16_384 {
        let enc = (val as u16) | 0x4000;
        buf[*pos..*pos + 2].copy_from_slice(&enc.to_be_bytes());
        *pos += 2;
    } else {
        let enc = (val as u32) | 0x8000_0000;
        buf[*pos..*pos + 4].copy_from_slice(&enc.to_be_bytes());
        *pos += 4;
    }
}

/// Helper functions built directly atop `CryptoProvider` (RFC 9420 §8 KDF helpers).
/// Uses a zero-allocation `[u8; 128]` stack fast path for `HkdfLabel` when `total <= 128`.
pub fn expand_with_label<P: CryptoProvider>(
    suite: CipherSuite,
    secret: &[u8],
    label: &[u8],
    context: &[u8],
    length: usize,
) -> Result<SecretBytes> {
    let max_len = 255 * suite.hash_len();
    if length > max_len || length > u16::MAX as usize {
        return Err(Error::LengthOverflow);
    }
    let full_label_len = 8 + label.len();
    let total_len = 2
        + crate::codec::varint_len(full_label_len)
        + full_label_len
        + crate::codec::varint_len(context.len())
        + context.len();
    if total_len <= 128 {
        let mut stack_buf = [0u8; 128];
        let mut pos = 0usize;
        stack_buf[0..2].copy_from_slice(&(length as u16).to_be_bytes());
        pos += 2;
        write_varint_stack(&mut stack_buf, &mut pos, full_label_len);
        stack_buf[pos..pos + 8].copy_from_slice(b"MLS 1.0 ");
        pos += 8;
        stack_buf[pos..pos + label.len()].copy_from_slice(label);
        pos += label.len();
        write_varint_stack(&mut stack_buf, &mut pos, context.len());
        stack_buf[pos..pos + context.len()].copy_from_slice(context);
        pos += context.len();
        return P::hkdf_expand(suite, secret, &stack_buf[..pos], length);
    }
    let mut w = Writer::with_capacity(total_len);
    w.write_u16(length as u16);
    w.write_varint(full_label_len)?;
    w.write_bytes(b"MLS 1.0 ");
    w.write_bytes(label);
    w.write_opaque(context)?;
    P::hkdf_expand(suite, secret, w.as_slice(), length)
}

pub fn derive_secret<P: CryptoProvider>(
    suite: CipherSuite,
    secret: &[u8],
    label: &[u8],
) -> Result<SecretBytes> {
    expand_with_label::<P>(suite, secret, label, &[], suite.hash_len())
}

pub fn ref_hash<P: CryptoProvider>(
    suite: CipherSuite,
    label: &[u8],
    value: &[u8],
) -> Result<Vec<u8>> {
    let mut w = Writer::with_capacity(label.len() + value.len() + 8);
    w.write_opaque(label)?;
    w.write_opaque(value)?;
    Ok(P::hash(suite, w.as_slice()))
}

pub fn encode_sign_content(label: &[u8], content: &[u8]) -> Result<SecretBytes> {
    let full_label_len = 8 + label.len();
    let exact_len =
        crate::codec::opaque_wire_len(full_label_len) + crate::codec::opaque_wire_len(content.len());
    let mut sw = crate::codec::SecretWriter::with_capacity(exact_len);
    {
        let w = sw.writer();
        w.write_varint(full_label_len)?;
        w.write_bytes(b"MLS 1.0 ");
        w.write_bytes(label);
        w.write_opaque(content)?;
    }
    debug_assert_eq!(sw.len(), exact_len);
    Ok(sw.into_secret_bytes())
}

pub fn sign_with_label<P: CryptoProvider>(
    suite: CipherSuite,
    seed32: &[u8; 32],
    label: &[u8],
    content: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<Vec<u8>> {
    let sign_content = encode_sign_content(label, content)?;
    P::sign_raw(suite, seed32, sign_content.as_slice(), rng)
}

/// Sign using a cached pre-expanded `ExpandedSigKey` when `P::USES_STANDARD_SIG` is true,
/// avoiding ML-DSA-44 key expansion on every message/commit (and avoiding eager expansion on custom providers, I-04).
pub fn sign_with_label_cached<P: CryptoProvider>(
    suite: CipherSuite,
    cached: Option<&ExpandedSigKey>,
    seed32: &[u8; 32],
    label: &[u8],
    content: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<Vec<u8>> {
    let sign_content = encode_sign_content(label, content)?;
    if P::USES_STANDARD_SIG
        && let Some(key) = cached
    {
        key.sign_raw(sign_content.as_slice(), rng)
    } else {
        P::sign_raw(suite, seed32, sign_content.as_slice(), rng)
    }
}

pub fn verify_with_label<P: CryptoProvider>(
    suite: CipherSuite,
    pk: &[u8],
    label: &[u8],
    content: &[u8],
    signature: &[u8],
) -> Result<()> {
    let sign_content = encode_sign_content(label, content)?;
    P::verify_raw(suite, pk, sign_content.as_slice(), signature)
}

/// Streaming zero-allocation HMAC-SHA256 over multiple slices (used for Snapshot v2 MAC + AAD
/// so multi-megabyte snapshots are NEVER copied into a temporary buffer during restore/encode!).
pub fn hmac_sha256_chunks(key: &[u8], chunks: &[&[u8]]) -> Result<[u8; 32]> {
    let mut mac = <Hmac<Sha256>>::new_from_slice(key).map_err(|_| Error::CryptoError)?;
    for chunk in chunks {
        Mac::update(&mut mac, chunk);
    }
    let mut tag = mac.finalize().into_bytes();
    let mut out = [0u8; 32];
    out.copy_from_slice(&tag);
    tag.zeroize();
    Ok(out)
}

pub fn sha3_256(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    for p in parts {
        sha3::Digest::update(&mut h, p);
    }
    let mut digest = sha3::Digest::finalize(h);
    let mut out = [0u8; 32];
    out.copy_from_slice(&digest);
    digest.zeroize();
    out
}

/// Zeroizing SHA3-256 returning a `SecretArray<32>` directly (used for X-Wing combiner).
pub fn sha3_256_secret(parts: &[&[u8]]) -> SecretArray<32> {
    let mut h = Sha3_256::new();
    for p in parts {
        sha3::Digest::update(&mut h, p);
    }
    let mut digest = sha3::Digest::finalize(h);
    let mut out = SecretArray::<32>::zeroed();
    out.as_mut_array().copy_from_slice(&digest);
    digest.zeroize();
    out
}

pub fn shake256_into(parts: &[&[u8]], out: &mut [u8]) {
    let mut xof = Shake256::default();
    for p in parts {
        xof.update(p);
    }
    let mut reader = xof.finalize_xof();
    reader.read(out);
}

// --- Shared classical + ML-DSA-44 implementation ---

fn hash_impl(suite: CipherSuite, data: &[u8]) -> Vec<u8> {
    if suite.hash_len() == 48 {
        Sha384::digest(data).to_vec()
    } else {
        Sha256::digest(data).to_vec()
    }
}

fn hmac_impl(suite: CipherSuite, key: &[u8], data: &[u8]) -> Result<Vec<u8>> {
    if suite.hash_len() == 48 {
        let mut mac = <Hmac<Sha384>>::new_from_slice(key).map_err(|_| Error::CryptoError)?;
        Mac::update(&mut mac, data);
        Ok(mac.finalize().into_bytes().to_vec())
    } else {
        let mut mac = <Hmac<Sha256>>::new_from_slice(key).map_err(|_| Error::CryptoError)?;
        Mac::update(&mut mac, data);
        Ok(mac.finalize().into_bytes().to_vec())
    }
}

/// Explicit zeroizing RFC 5869 §2.2 HKDF-Extract using `Hmac<Sha256/Sha384>` (zeroized on drop).
fn hkdf_extract_impl(suite: CipherSuite, salt: &[u8], ikm: &[u8]) -> SecretBytes {
    if suite.hash_len() == 48 {
        let zero = [0u8; 48];
        let key = if salt.is_empty() { &zero[..] } else { salt };
        let Ok(mut mac) = <Hmac<Sha384>>::new_from_slice(key) else {
            return SecretBytes::zeroed(48);
        };
        Mac::update(&mut mac, ikm);
        let mut tag = mac.finalize().into_bytes();
        let out = SecretBytes::from_slice(&tag);
        tag.zeroize();
        out
    } else {
        let zero = [0u8; 32];
        let key = if salt.is_empty() { &zero[..] } else { salt };
        let Ok(mut mac) = <Hmac<Sha256>>::new_from_slice(key) else {
            return SecretBytes::zeroed(32);
        };
        Mac::update(&mut mac, ikm);
        let mut tag = mac.finalize().into_bytes();
        let out = SecretBytes::from_slice(&tag);
        tag.zeroize();
        out
    }
}

/// Explicit zeroizing RFC 5869 §2.3 HKDF-Expand using `Hmac<Sha256/Sha384>` (zeroized on drop).
fn hkdf_expand_impl(
    suite: CipherSuite,
    prk: &[u8],
    info: &[u8],
    out_len: usize,
) -> Result<SecretBytes> {
    let nh = suite.hash_len();
    if prk.len() < nh || out_len > 255 * nh {
        return Err(Error::CryptoError);
    }
    let mut out = SecretBytes::zeroed(out_len);
    if out_len == 0 {
        return Ok(out);
    }
    let n_blocks = out_len.div_ceil(nh);
    let mut written = 0usize;
    if nh == 48 {
        let mut prev = [0u8; 48];
        let mut has_prev = false;
        for ctr in 1..=n_blocks {
            let mut mac = <Hmac<Sha384>>::new_from_slice(prk).map_err(|_| Error::CryptoError)?;
            if has_prev {
                Mac::update(&mut mac, &prev);
            }
            Mac::update(&mut mac, info);
            Mac::update(&mut mac, &[ctr as u8]);
            let mut block = mac.finalize().into_bytes();
            let take = (out_len - written).min(48);
            out.as_mut_slice()[written..written + take].copy_from_slice(&block[..take]);
            prev.copy_from_slice(&block);
            block.zeroize();
            has_prev = true;
            written += take;
        }
        prev.zeroize();
    } else {
        let mut prev = [0u8; 32];
        let mut has_prev = false;
        for ctr in 1..=n_blocks {
            let mut mac = <Hmac<Sha256>>::new_from_slice(prk).map_err(|_| Error::CryptoError)?;
            if has_prev {
                Mac::update(&mut mac, &prev);
            }
            Mac::update(&mut mac, info);
            Mac::update(&mut mac, &[ctr as u8]);
            let mut block = mac.finalize().into_bytes();
            let take = (out_len - written).min(32);
            out.as_mut_slice()[written..written + take].copy_from_slice(&block[..take]);
            prev.copy_from_slice(&block);
            block.zeroize();
            has_prev = true;
            written += take;
        }
        prev.zeroize();
    }
    Ok(out)
}

fn aead_seal_impl(
    suite: CipherSuite,
    key: &[u8],
    nonce: &[u8],
    aad: &[u8],
    plaintext: &[u8],
) -> Result<Vec<u8>> {
    if key.len() != suite.aead_key_len() || nonce.len() != 12 {
        return Err(Error::InvalidKeyLength);
    }
    let payload = Payload {
        msg: plaintext,
        aad,
    };
    match suite.aead_id() {
        0x0001 => {
            let cipher = Aes128Gcm::new_from_slice(key).map_err(|_| Error::InvalidKeyLength)?;
            let n: [u8; 12] = nonce.try_into().map_err(|_| Error::InvalidKeyLength)?;
            cipher.encrypt(&n.into(), payload).map_err(|_| Error::CryptoError)
        }
        0x0003 => {
            let cipher =
                ChaCha20Poly1305::new_from_slice(key).map_err(|_| Error::InvalidKeyLength)?;
            let n: [u8; 12] = nonce.try_into().map_err(|_| Error::InvalidKeyLength)?;
            cipher.encrypt(&n.into(), payload).map_err(|_| Error::CryptoError)
        }
        _ => Err(Error::CryptoError),
    }
}

fn aead_open_impl(
    suite: CipherSuite,
    key: &[u8],
    nonce: &[u8],
    aad: &[u8],
    ciphertext: &[u8],
) -> Result<Vec<u8>> {
    if key.len() != suite.aead_key_len() || nonce.len() != 12 || ciphertext.len() < 16 {
        return Err(Error::DecryptionFailed);
    }
    let payload = Payload {
        msg: ciphertext,
        aad,
    };
    match suite.aead_id() {
        0x0001 => {
            let cipher = Aes128Gcm::new_from_slice(key).map_err(|_| Error::InvalidKeyLength)?;
            let n: [u8; 12] = nonce.try_into().map_err(|_| Error::InvalidKeyLength)?;
            cipher
                .decrypt(&n.into(), payload)
                .map_err(|_| Error::DecryptionFailed)
        }
        0x0003 => {
            let cipher =
                ChaCha20Poly1305::new_from_slice(key).map_err(|_| Error::InvalidKeyLength)?;
            let n: [u8; 12] = nonce.try_into().map_err(|_| Error::InvalidKeyLength)?;
            cipher
                .decrypt(&n.into(), payload)
                .map_err(|_| Error::DecryptionFailed)
        }
        _ => Err(Error::CryptoError),
    }
}

fn x25519_public_impl(sk: &[u8; 32]) -> [u8; 32] {
    let secret = X25519Sk::from(*sk);
    X25519Pk::from(&secret).to_bytes()
}

fn x25519_dh_impl(sk: &[u8; 32], pk: &[u8; 32]) -> Result<SecretArray<32>> {
    validate_x25519_pk(pk)?;
    let secret = X25519Sk::from(*sk);
    let shared = secret.diffie_hellman(&X25519Pk::from(*pk));
    if !shared.was_contributory() {
        return Err(Error::InvalidPublicKey);
    }
    let mut raw = shared.to_bytes();
    let out = SecretArray::from_slice(&raw)?;
    raw.zeroize();
    Ok(out)
}

/// Maximum FIPS 204 §5.2 ML-DSA-44 context string length in bytes (`0..=255`).
pub const MLDSA44_MAX_CONTEXT_LEN: usize = 255;

/// Derive the canonical 1,312-byte FIPS 204 ML-DSA-44 public verifying key from a 32-byte seed.
#[inline(never)]
pub fn mldsa44_public_key_from_seed(seed32: &[u8; 32]) -> Vec<u8> {
    let sk = Box::new(MlDsaSk::<MlDsa44>::from_seed(seed32.into()));
    sk.verifying_key().encode().to_vec()
}

/// Sign `msg` under FIPS 204 Algorithm 2 pure ML-DSA-44 (hedged randomized) with an explicit
/// domain-separation context string `ctx` (`ctx.len() <= 255`), returning the 2,420-byte signature.
/// Returns `Error::LimitExceeded` if `ctx.len() > MLDSA44_MAX_CONTEXT_LEN`.
#[inline(never)]
pub fn mldsa44_sign_with_context(
    seed32: &[u8; 32],
    msg: &[u8],
    ctx: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<Vec<u8>> {
    if ctx.len() > MLDSA44_MAX_CONTEXT_LEN {
        return Err(Error::LimitExceeded);
    }
    let sk = Box::new(MlDsaSk::<MlDsa44>::from_seed(seed32.into()));
    let sig = sk
        .expanded_key()
        .sign_randomized(msg, ctx, rng)
        .map_err(|_| Error::CryptoError)?;
    Ok(sig.encode().to_vec())
}

#[inline(never)]
fn decode_mldsa44_sig(sig_arr: &[u8; 2420]) -> Option<Box<MlDsaSig<MlDsa44>>> {
    MlDsaSig::<MlDsa44>::decode(sig_arr.into()).map(Box::new)
}

/// Verify a 2,420-byte FIPS 204 ML-DSA-44 signature over `(msg, ctx)` against a 1,312-byte
/// public verifying key `pk` (`ctx.len() <= 255`).
/// Returns `Error::LimitExceeded` if `ctx.len() > MLDSA44_MAX_CONTEXT_LEN`.
#[inline(never)]
pub fn mldsa44_verify_with_context(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> Result<()> {
    if ctx.len() > MLDSA44_MAX_CONTEXT_LEN {
        return Err(Error::LimitExceeded);
    }
    let pk_arr: &[u8; 1312] = pk.try_into().map_err(|_| Error::InvalidPublicKey)?;
    let sig_arr: &[u8; 2420] = sig.try_into().map_err(|_| Error::InvalidSignature)?;
    let vk = Box::new(MlDsaVk::<MlDsa44>::decode(pk_arr.into()));
    let decoded_sig = decode_mldsa44_sig(sig_arr).ok_or(Error::InvalidSignature)?;
    if vk.verify_with_context(msg, ctx, &decoded_sig) {
        Ok(())
    } else {
        Err(Error::InvalidSignature)
    }
}

fn sig_public_key_impl(suite: CipherSuite, seed32: &[u8; 32]) -> Vec<u8> {
    if suite.is_mldsa44() {
        mldsa44_public_key_from_seed(seed32)
    } else {
        let sk = EdSigningKey::from_bytes(seed32);
        sk.verifying_key().to_bytes().to_vec()
    }
}

#[inline]
fn ed25519_is_canonical_y(pk: &[u8; 32]) -> bool {
    !((pk[31] & 0x7f) == 0x7f && pk[1..31] == [0xff; 30] && pk[0] >= 0xed)
}

/// Direct FIPS 203 §7.2 ML-KEM-768 encapsulation key check:
/// `ek.len() == 1184` and all 768 packed 12-bit polynomial coefficients `< 3329` (no NTT expansion!).
#[inline]
pub fn validate_mlkem768_pk_direct(ek: &[u8]) -> Result<()> {
    if ek.len() != 1184 {
        return Err(Error::InvalidPublicKey);
    }
    for chunk in ek[..1152].as_chunks::<3>().0 {
        let c0 = u16::from(chunk[0]) | ((u16::from(chunk[1]) & 0x0f) << 8);
        let c1 = (u16::from(chunk[1]) >> 4) | (u16::from(chunk[2]) << 4);
        if c0 >= 3329 || c1 >= 3329 {
            return Err(Error::InvalidPublicKey);
        }
    }
    Ok(())
}

fn validate_sig_key_impl(suite: CipherSuite, pk: &[u8]) -> Result<()> {
    if suite.is_mldsa44() {
        // FIPS 204 §7.2 Algorithm 23: pkDecode accepts any 1312-byte encoding; skip redundant 4x4 matrix expansion.
        if pk.len() == 1312 {
            Ok(())
        } else {
            Err(Error::InvalidPublicKey)
        }
    } else {
        let arr: [u8; 32] = pk.try_into().map_err(|_| Error::InvalidPublicKey)?;
        if !ed25519_is_canonical_y(&arr) {
            return Err(Error::InvalidPublicKey);
        }
        let vk = EdVerifyingKey::from_bytes(&arr).map_err(|_| Error::InvalidPublicKey)?;
        if vk.is_weak() {
            return Err(Error::InvalidPublicKey);
        }
        Ok(())
    }
}

fn sign_raw_impl(
    suite: CipherSuite,
    seed32: &[u8; 32],
    msg: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<Vec<u8>> {
    if suite.is_mldsa44() {
        mldsa44_sign_with_context(seed32, msg, &[], rng)
    } else {
        let sk = EdSigningKey::from_bytes(seed32);
        Ok(sk.sign(msg).to_bytes().to_vec())
    }
}

fn verify_raw_impl(suite: CipherSuite, pk: &[u8], msg: &[u8], sig: &[u8]) -> Result<()> {
    if suite.is_mldsa44() {
        mldsa44_verify_with_context(pk, msg, &[], sig)
    } else {
        let pk_arr: [u8; 32] = pk.try_into().map_err(|_| Error::InvalidPublicKey)?;
        if !ed25519_is_canonical_y(&pk_arr) {
            return Err(Error::InvalidPublicKey);
        }
        let sig_arr: [u8; 64] = sig.try_into().map_err(|_| Error::InvalidSignature)?;
        let vk = EdVerifyingKey::from_bytes(&pk_arr).map_err(|_| Error::InvalidPublicKey)?;
        if vk.is_weak() {
            return Err(Error::InvalidPublicKey);
        }
        let ed_sig = EdSignature::from_bytes(&sig_arr);
        vk.verify_strict(msg, &ed_sig)
            .map_err(|_| Error::InvalidSignature)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand_core::{Rng, TryCryptoRng, TryRng};

    struct TestRng(u64);
    impl TryRng for TestRng {
        type Error = core::convert::Infallible;
        fn try_next_u32(&mut self) -> core::result::Result<u32, Self::Error> {
            Ok(self.try_next_u64()? as u32)
        }
        fn try_next_u64(&mut self) -> core::result::Result<u64, Self::Error> {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            Ok(self.0)
        }
        fn try_fill_bytes(&mut self, dest: &mut [u8]) -> core::result::Result<(), Self::Error> {
            for chunk in dest.chunks_mut(8) {
                let b = self.try_next_u64()?.to_le_bytes();
                chunk.copy_from_slice(&b[..chunk.len()]);
            }
            Ok(())
        }
    }
    impl TryCryptoRng for TestRng {}

    #[test]
    fn sign_verify_all_4_suites_and_mlkem_parity() {
        let mut rng = TestRng(42);
        let mut seed = [0u8; 32];
        rng.fill_bytes(&mut seed);
        for suite in CipherSuite::ALL {
            let pk = RustCryptoProvider::sig_public_key(suite, &seed);
            assert_eq!(pk.len(), suite.sig_pk_len());
            assert!(RustCryptoProvider::validate_sig_key(suite, &pk).is_ok());
            let sig = sign_with_label::<RustCryptoProvider>(suite, &seed, b"TestLabel", b"hello", &mut rng).unwrap();
            assert_eq!(sig.len(), suite.sig_len());
            assert!(verify_with_label::<RustCryptoProvider>(suite, &pk, b"TestLabel", b"hello", &sig).is_ok());
            assert!(verify_with_label::<RustCryptoProvider>(suite, &pk, b"TestLabel", b"tampered", &sig).is_err());
        }

        let seed64 = [7u8; 64];
        let seed32 = [9u8; 32];
        let ek = RustCryptoProvider::mlkem768_pk_from_seed(&seed64);
        assert!(RustCryptoProvider::mlkem768_validate_pk(&ek).is_ok());
        let (ct, ss1) = RustCryptoProvider::mlkem768_encaps(&ek, &seed32).unwrap();
        let ss2 = RustCryptoProvider::mlkem768_decaps(&seed64, &ct).unwrap();
        assert_eq!(ss1.as_slice(), ss2.as_slice());

        #[cfg(feature = "libcrux-pq")]
        {
            let ek2 = LibcruxPqProvider::mlkem768_pk_from_seed(&seed64);
            assert_eq!(ek, ek2);
            let (ct2, ss3) = LibcruxPqProvider::mlkem768_encaps(&ek2, &seed32).unwrap();
            assert_eq!(ct, ct2);
            assert_eq!(ss1.as_slice(), ss3.as_slice());
            let ss4 = LibcruxPqProvider::mlkem768_decaps(&seed64, &ct).unwrap();
            assert_eq!(ss1.as_slice(), ss4.as_slice());
        }
    }
}
