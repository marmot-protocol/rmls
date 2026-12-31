//! Concrete `CryptoProvider` backends: `RustCryptoProvider` (default, pure Rust)
//! and optional `LibcruxPqProvider` (`--features libcrux-pq`).

use ml_kem::{
    DecapsulationKey, EncapsulationKey, MlKem768,
    kem::{Decapsulate as _, KeyExport as _},
};
use rand_core::CryptoRng;
use zeroize::Zeroize as _;

use crate::types::{CipherSuite, Error, Result, SecretArray, SecretBytes};

use super::{
    CryptoProvider, aead_open_impl, aead_seal_impl, hash_impl, hkdf_expand_impl, hkdf_extract_impl,
    hmac_impl, sig_public_key_impl, sign_raw_impl, validate_mlkem768_pk_direct,
    validate_sig_key_impl, verify_raw_impl, x25519_dh_impl, x25519_public_impl,
};

/// Default pure-Rust cryptographic provider (RustCrypto + Dalek, zero C dependencies).
pub struct RustCryptoProvider;

impl CryptoProvider for RustCryptoProvider {
    const USES_STANDARD_SIG: bool = true;

    fn hash(suite: CipherSuite, data: &[u8]) -> Vec<u8> {
        hash_impl(suite, data)
    }
    fn hmac(suite: CipherSuite, key: &[u8], data: &[u8]) -> Result<Vec<u8>> {
        hmac_impl(suite, key, data)
    }
    fn hkdf_extract(suite: CipherSuite, salt: &[u8], ikm: &[u8]) -> SecretBytes {
        hkdf_extract_impl(suite, salt, ikm)
    }
    fn hkdf_expand(
        suite: CipherSuite,
        prk: &[u8],
        info: &[u8],
        out_len: usize,
    ) -> Result<SecretBytes> {
        hkdf_expand_impl(suite, prk, info, out_len)
    }
    fn aead_seal(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        plaintext: &[u8],
    ) -> Result<Vec<u8>> {
        aead_seal_impl(suite, key, nonce, aad, plaintext)
    }
    fn aead_open(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        ciphertext: &[u8],
    ) -> Result<Vec<u8>> {
        aead_open_impl(suite, key, nonce, aad, ciphertext)
    }
    fn x25519_public(sk: &[u8; 32]) -> [u8; 32] {
        x25519_public_impl(sk)
    }
    fn x25519_dh(sk: &[u8; 32], pk: &[u8; 32]) -> Result<SecretArray<32>> {
        x25519_dh_impl(sk, pk)
    }

    #[inline(never)]
    fn mlkem768_pk_from_seed(seed64: &[u8; 64]) -> Vec<u8> {
        let dk = Box::new(DecapsulationKey::<MlKem768>::from_seed((*seed64).into()));
        dk.encapsulation_key().to_bytes().to_vec()
    }

    #[inline]
    fn mlkem768_validate_pk(ek: &[u8]) -> Result<()> {
        validate_mlkem768_pk_direct(ek)
    }

    #[inline(never)]
    fn mlkem768_encaps(ek: &[u8], seed32: &[u8; 32]) -> Result<(Vec<u8>, SecretArray<32>)> {
        let arr: &[u8; 1184] = ek.try_into().map_err(|_| Error::InvalidPublicKey)?;
        let parsed = Box::new(
            EncapsulationKey::<MlKem768>::new(arr.into()).map_err(|_| Error::InvalidPublicKey)?,
        );
        let (ct, mut ss) = parsed.encapsulate_deterministic(seed32.into());
        let out = SecretArray::<32>::from_slice(&ss)?;
        ss.zeroize();
        Ok((ct.to_vec(), out))
    }

    #[inline(never)]
    fn mlkem768_decaps(seed64: &[u8; 64], ct: &[u8]) -> Result<SecretArray<32>> {
        let ct_arr: &[u8; 1088] = ct.try_into().map_err(|_| Error::DecryptionFailed)?;
        let dk = Box::new(DecapsulationKey::<MlKem768>::from_seed((*seed64).into()));
        let mut ss = dk.decapsulate(ct_arr.into());
        let out = SecretArray::<32>::from_slice(&ss)?;
        ss.zeroize();
        Ok(out)
    }

    fn sig_public_key(suite: CipherSuite, seed32: &[u8; 32]) -> Vec<u8> {
        sig_public_key_impl(suite, seed32)
    }
    fn validate_sig_key(suite: CipherSuite, pk: &[u8]) -> Result<()> {
        validate_sig_key_impl(suite, pk)
    }
    fn sign_raw(
        suite: CipherSuite,
        seed32: &[u8; 32],
        msg: &[u8],
        rng: &mut impl CryptoRng,
    ) -> Result<Vec<u8>> {
        sign_raw_impl(suite, seed32, msg, rng)
    }
    fn verify_raw(suite: CipherSuite, pk: &[u8], msg: &[u8], sig: &[u8]) -> Result<()> {
        verify_raw_impl(suite, pk, msg, sig)
    }
}

/// Optional `libcrux-ml-kem` cryptographic provider (`--features libcrux-pq`).
#[cfg(feature = "libcrux-pq")]
pub struct LibcruxPqProvider;

#[cfg(feature = "libcrux-pq")]
impl CryptoProvider for LibcruxPqProvider {
    const USES_STANDARD_SIG: bool = true;

    fn hash(suite: CipherSuite, data: &[u8]) -> Vec<u8> {
        hash_impl(suite, data)
    }
    fn hmac(suite: CipherSuite, key: &[u8], data: &[u8]) -> Result<Vec<u8>> {
        hmac_impl(suite, key, data)
    }
    fn hkdf_extract(suite: CipherSuite, salt: &[u8], ikm: &[u8]) -> SecretBytes {
        hkdf_extract_impl(suite, salt, ikm)
    }
    fn hkdf_expand(
        suite: CipherSuite,
        prk: &[u8],
        info: &[u8],
        out_len: usize,
    ) -> Result<SecretBytes> {
        hkdf_expand_impl(suite, prk, info, out_len)
    }
    fn aead_seal(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        plaintext: &[u8],
    ) -> Result<Vec<u8>> {
        aead_seal_impl(suite, key, nonce, aad, plaintext)
    }
    fn aead_open(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        ciphertext: &[u8],
    ) -> Result<Vec<u8>> {
        aead_open_impl(suite, key, nonce, aad, ciphertext)
    }
    fn x25519_public(sk: &[u8; 32]) -> [u8; 32] {
        x25519_public_impl(sk)
    }
    fn x25519_dh(sk: &[u8; 32], pk: &[u8; 32]) -> Result<SecretArray<32>> {
        x25519_dh_impl(sk, pk)
    }

    #[inline(never)]
    fn mlkem768_pk_from_seed(seed64: &[u8; 64]) -> Vec<u8> {
        use libcrux_ml_kem::mlkem768::portable::unpacked;
        let mut kp = Box::new(unpacked::init_key_pair());
        unpacked::generate_key_pair_mut(*seed64, &mut kp);
        let mut pk = libcrux_ml_kem::mlkem768::MlKem768PublicKey::from([0u8; 1184]);
        unpacked::key_pair_serialized_public_key_mut(&kp, &mut pk);
        pk.as_slice().to_vec()
    }

    #[inline]
    fn mlkem768_validate_pk(ek: &[u8]) -> Result<()> {
        validate_mlkem768_pk_direct(ek)
    }

    #[inline(never)]
    fn mlkem768_encaps(ek: &[u8], seed32: &[u8; 32]) -> Result<(Vec<u8>, SecretArray<32>)> {
        use libcrux_ml_kem::mlkem768::portable::unpacked;
        validate_mlkem768_pk_direct(ek)?;
        let arr: [u8; 1184] = ek.try_into().map_err(|_| Error::InvalidPublicKey)?;
        let pk = libcrux_ml_kem::mlkem768::MlKem768PublicKey::from(arr);
        let mut unpacked_pk = Box::new(unpacked::init_public_key());
        unpacked::unpacked_public_key(&pk, &mut unpacked_pk);
        let (ct, mut ss) = unpacked::encapsulate(&unpacked_pk, *seed32);
        let out = SecretArray::<32>::from_slice(&ss)?;
        ss.zeroize();
        Ok((ct.as_slice().to_vec(), out))
    }

    #[inline(never)]
    fn mlkem768_decaps(seed64: &[u8; 64], ct: &[u8]) -> Result<SecretArray<32>> {
        use libcrux_ml_kem::mlkem768::portable::unpacked;
        let ct_arr: [u8; 1088] = ct.try_into().map_err(|_| Error::DecryptionFailed)?;
        let mut kp = Box::new(unpacked::init_key_pair());
        unpacked::generate_key_pair_mut(*seed64, &mut kp);
        let ct_obj = libcrux_ml_kem::mlkem768::MlKem768Ciphertext::from(ct_arr);
        let mut ss = unpacked::decapsulate(&kp, &ct_obj);
        let out = SecretArray::<32>::from_slice(&ss)?;
        ss.zeroize();
        Ok(out)
    }

    fn sig_public_key(suite: CipherSuite, seed32: &[u8; 32]) -> Vec<u8> {
        sig_public_key_impl(suite, seed32)
    }
    fn validate_sig_key(suite: CipherSuite, pk: &[u8]) -> Result<()> {
        validate_sig_key_impl(suite, pk)
    }
    fn sign_raw(
        suite: CipherSuite,
        seed32: &[u8; 32],
        msg: &[u8],
        rng: &mut impl CryptoRng,
    ) -> Result<Vec<u8>> {
        sign_raw_impl(suite, seed32, msg, rng)
    }
    fn verify_raw(suite: CipherSuite, pk: &[u8], msg: &[u8], sig: &[u8]) -> Result<()> {
        verify_raw_impl(suite, pk, msg, sig)
    }
}
