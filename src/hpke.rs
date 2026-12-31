//! RFC 9180 HPKE Base mode for DHKEM(X25519, HKDF-SHA256) (`0x0020`)
//! and X-Wing (`0x647a`, ML-KEM-768 + X25519, `draft-connolly-cfrg-xwing-kem`).

use rand_core::CryptoRng;

use crate::codec::Writer;
use crate::crypto::{CryptoProvider, sha3_256_secret, shake256_into, validate_x25519_pk};
use crate::types::{CipherSuite, Error, HpkeCiphertext, Result, SecretArray, SecretBytes};

const XWING_LABEL: &[u8; 6] = b"\\.//^\\";

/// Build the 10-byte KEM suite ID `"KEM" || kem_id` (used inside LabeledExtract/Expand).
fn kem_suite_id(suite: CipherSuite) -> [u8; 5] {
    let id = suite.kem_id().to_be_bytes();
    [b'K', b'E', b'M', id[0], id[1]]
}

/// Build the 10-byte HPKE suite ID `"HPKE" || kem_id || kdf_id || aead_id`.
fn hpke_suite_id(suite: CipherSuite) -> [u8; 10] {
    let kem = suite.kem_id().to_be_bytes();
    let kdf = suite.kdf_id().to_be_bytes();
    let aead = suite.aead_id().to_be_bytes();
    [
        b'H', b'P', b'K', b'E', kem[0], kem[1], kdf[0], kdf[1], aead[0], aead[1],
    ]
}

fn labeled_extract<P: CryptoProvider>(
    suite: CipherSuite,
    kdf_suite: CipherSuite,
    suite_id: &[u8],
    salt: &[u8],
    label: &[u8],
    ikm: &[u8],
) -> SecretBytes {
    let _ = suite;
    let mut labeled_ikm = SecretBytes::zeroed(7 + suite_id.len() + label.len() + ikm.len());
    let buf = labeled_ikm.as_mut_slice();
    let mut pos = 0;
    buf[pos..pos + 7].copy_from_slice(b"HPKE-v1");
    pos += 7;
    buf[pos..pos + suite_id.len()].copy_from_slice(suite_id);
    pos += suite_id.len();
    buf[pos..pos + label.len()].copy_from_slice(label);
    pos += label.len();
    buf[pos..pos + ikm.len()].copy_from_slice(ikm);
    P::hkdf_extract(kdf_suite, salt, buf)
}

fn labeled_expand<P: CryptoProvider>(
    kdf_suite: CipherSuite,
    suite_id: &[u8],
    prk: &[u8],
    label: &[u8],
    info: &[u8],
    len: usize,
) -> Result<SecretBytes> {
    if len > u16::MAX as usize {
        return Err(Error::LengthOverflow);
    }
    let mut labeled_info = Vec::with_capacity(2 + 7 + suite_id.len() + label.len() + info.len());
    labeled_info.extend_from_slice(&(len as u16).to_be_bytes());
    labeled_info.extend_from_slice(b"HPKE-v1");
    labeled_info.extend_from_slice(suite_id);
    labeled_info.extend_from_slice(label);
    labeled_info.extend_from_slice(info);
    P::hkdf_expand(kdf_suite, prk, &labeled_info, len)
}

/// DHKEM(X25519, HKDF-SHA256) always uses SHA-256 for its KEM KDF (RFC 9180 §7.1).
const DHKEM_KDF_SUITE: CipherSuite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;

/// Derive an HPKE key pair `(sk: SecretArray<32>, pk: Vec<u8>)` from `ikm`.
pub fn derive_key_pair<P: CryptoProvider>(
    suite: CipherSuite,
    ikm: &[u8],
) -> Result<(SecretArray<32>, Vec<u8>)> {
    let kem_id = kem_suite_id(suite);
    if suite.is_xwing() {
        // draft-ietf-hpke-pq: SHAKE256(ikm || "HPKE-v1" || "KEM" || 0x647a || 0x000d || "DeriveKeyPair" || 0x0020)
        let mut suffix = [0u8; 7 + 5 + 2 + 13 + 2];
        suffix[0..7].copy_from_slice(b"HPKE-v1");
        suffix[7..12].copy_from_slice(&kem_id);
        suffix[12..14].copy_from_slice(&13u16.to_be_bytes());
        suffix[14..27].copy_from_slice(b"DeriveKeyPair");
        suffix[27..29].copy_from_slice(&32u16.to_be_bytes());
        let mut seed = SecretArray::<32>::zeroed();
        shake256_into(&[ikm, &suffix], seed.as_mut_array());
        let pk = public_from_private::<P>(suite, seed.as_array())?;
        Ok((seed, pk))
    } else {
        let dkp_prk = labeled_extract::<P>(suite, DHKEM_KDF_SUITE, &kem_id, &[], b"dkp_prk", ikm);
        let sk_bytes =
            labeled_expand::<P>(DHKEM_KDF_SUITE, &kem_id, dkp_prk.as_slice(), b"sk", &[], 32)?;
        let sk = SecretArray::<32>::from_slice(sk_bytes.as_slice())?;
        let pk = P::x25519_public(sk.as_array()).to_vec();
        Ok((sk, pk))
    }
}

/// Compute HPKE public key from a 32-byte private key seed.
pub fn public_from_private<P: CryptoProvider>(
    suite: CipherSuite,
    sk: &[u8; 32],
) -> Result<Vec<u8>> {
    if suite.is_xwing() {
        let mut expanded = SecretArray::<96>::zeroed();
        shake256_into(&[sk], expanded.as_mut_array());
        let mut mlkem_seed = SecretArray::<64>::zeroed();
        mlkem_seed
            .as_mut_array()
            .copy_from_slice(&expanded.as_slice()[0..64]);
        let mut x_sk = SecretArray::<32>::zeroed();
        x_sk.as_mut_array()
            .copy_from_slice(&expanded.as_slice()[64..96]);
        let pk_m = P::mlkem768_pk_from_seed(mlkem_seed.as_array());
        let pk_x = P::x25519_public(x_sk.as_array());
        let mut pk = Vec::with_capacity(1216);
        pk.extend_from_slice(&pk_m);
        pk.extend_from_slice(&pk_x);
        Ok(pk)
    } else {
        Ok(P::x25519_public(sk).to_vec())
    }
}

/// Validate an HPKE public key (length + canonical encoding + small-order rejection).
pub fn validate_public_key<P: CryptoProvider>(suite: CipherSuite, pk: &[u8]) -> Result<()> {
    if pk.len() != suite.hpke_pk_len() {
        return Err(Error::InvalidPublicKey);
    }
    if suite.is_xwing() {
        P::mlkem768_validate_pk(&pk[0..1184])?;
        let x_pk: [u8; 32] = pk[1184..1216]
            .try_into()
            .map_err(|_| Error::InvalidPublicKey)?;
        validate_x25519_pk(&x_pk)?;
        Ok(())
    } else {
        let x_pk: [u8; 32] = pk.try_into().map_err(|_| Error::InvalidPublicKey)?;
        validate_x25519_pk(&x_pk)
    }
}

fn dhkem_extract_and_expand<P: CryptoProvider>(
    suite: CipherSuite,
    dh: &[u8; 32],
    enc: &[u8; 32],
    pk_r: &[u8; 32],
) -> Result<SecretArray<32>> {
    let kem_id = kem_suite_id(suite);
    let eae_prk = labeled_extract::<P>(suite, DHKEM_KDF_SUITE, &kem_id, &[], b"eae_prk", dh);
    let mut kem_ctx = [0u8; 64];
    kem_ctx[0..32].copy_from_slice(enc);
    kem_ctx[32..64].copy_from_slice(pk_r);
    let ss = labeled_expand::<P>(
        DHKEM_KDF_SUITE,
        &kem_id,
        eae_prk.as_slice(),
        b"shared_secret",
        &kem_ctx,
        32,
    )?;
    SecretArray::<32>::from_slice(ss.as_slice())
}

fn xwing_combine(ss_m: &[u8; 32], ss_x: &[u8; 32], ct_x: &[u8; 32], pk_x: &[u8; 32]) -> SecretArray<32> {
    sha3_256_secret(&[ss_m, ss_x, ct_x, pk_x, XWING_LABEL])
}

/// Encapsulate to `pk_r` using explicit randomness from `rng` (validates `pk_r` once!).
pub fn encap<P: CryptoProvider>(
    suite: CipherSuite,
    pk_r: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<(Vec<u8>, SecretArray<32>)> {
    if pk_r.len() != suite.hpke_pk_len() {
        return Err(Error::InvalidPublicKey);
    }
    if suite.is_xwing() {
        let pk_x: [u8; 32] = pk_r[1184..1216]
            .try_into()
            .map_err(|_| Error::InvalidPublicKey)?;
        validate_x25519_pk(&pk_x)?;
        let mut mlkem_seed = SecretArray::<32>::zeroed();
        let mut x_sk = SecretArray::<32>::zeroed();
        rng.fill_bytes(mlkem_seed.as_mut_array());
        rng.fill_bytes(x_sk.as_mut_array());
        let (ct_m, ss_m) = P::mlkem768_encaps(&pk_r[0..1184], mlkem_seed.as_array())?;
        let ct_x = P::x25519_public(x_sk.as_array());
        let ss_x = P::x25519_dh(x_sk.as_array(), &pk_x)?;
        let ss = xwing_combine(ss_m.as_array(), ss_x.as_array(), &ct_x, &pk_x);
        let mut enc = Vec::with_capacity(1120);
        enc.extend_from_slice(&ct_m);
        enc.extend_from_slice(&ct_x);
        Ok((enc, ss))
    } else {
        let pk_r_arr: [u8; 32] = pk_r.try_into().map_err(|_| Error::InvalidPublicKey)?;
        validate_x25519_pk(&pk_r_arr)?;
        let mut ikm_e = SecretArray::<32>::zeroed();
        rng.fill_bytes(ikm_e.as_mut_array());
        let (sk_e, pk_e) = derive_key_pair::<P>(suite, ikm_e.as_slice())?;
        let pk_e_arr: [u8; 32] = pk_e
            .as_slice()
            .try_into()
            .map_err(|_| Error::InvalidPublicKey)?;
        let dh = P::x25519_dh(sk_e.as_array(), &pk_r_arr)?;
        let ss = dhkem_extract_and_expand::<P>(suite, dh.as_array(), &pk_e_arr, &pk_r_arr)?;
        Ok((pk_e, ss))
    }
}

/// Decapsulate `enc` using recipient private seed `sk_r`.
pub fn decap<P: CryptoProvider>(
    suite: CipherSuite,
    sk_r: &[u8; 32],
    enc: &[u8],
) -> Result<SecretArray<32>> {
    if enc.len() != suite.hpke_ct_len() {
        return Err(Error::DecryptionFailed);
    }
    if suite.is_xwing() {
        let mut expanded = SecretArray::<96>::zeroed();
        shake256_into(&[sk_r], expanded.as_mut_array());
        let mut mlkem_seed = SecretArray::<64>::zeroed();
        mlkem_seed
            .as_mut_array()
            .copy_from_slice(&expanded.as_slice()[0..64]);
        let mut x_sk = SecretArray::<32>::zeroed();
        x_sk.as_mut_array()
            .copy_from_slice(&expanded.as_slice()[64..96]);
        let ss_m = P::mlkem768_decaps(mlkem_seed.as_array(), &enc[0..1088])?;
        let ct_x: [u8; 32] = enc[1088..1120]
            .try_into()
            .map_err(|_| Error::DecryptionFailed)?;
        let pk_x = P::x25519_public(x_sk.as_array());
        let ss_x = P::x25519_dh(x_sk.as_array(), &ct_x)?;
        Ok(xwing_combine(ss_m.as_array(), ss_x.as_array(), &ct_x, &pk_x))
    } else {
        let enc_arr: [u8; 32] = enc.try_into().map_err(|_| Error::DecryptionFailed)?;
        let pk_r = P::x25519_public(sk_r);
        let dh = P::x25519_dh(sk_r, &enc_arr)?;
        dhkem_extract_and_expand::<P>(suite, dh.as_array(), &enc_arr, &pk_r)
    }
}

/// RFC 9180 §5.1 KeyScheduleBase -> `(key, base_nonce, exporter_secret)`.
fn key_schedule_base<P: CryptoProvider>(
    suite: CipherSuite,
    shared_secret: &[u8; 32],
    info: &[u8],
) -> Result<(SecretBytes, SecretArray<12>, SecretBytes)> {
    let sid = hpke_suite_id(suite);
    let psk_id_hash = labeled_extract::<P>(suite, suite, &sid, &[], b"psk_id_hash", &[]);
    let info_hash = labeled_extract::<P>(suite, suite, &sid, &[], b"info_hash", info);
    let mut ks_context = Vec::with_capacity(1 + psk_id_hash.len() + info_hash.len());
    ks_context.push(0u8); // mode_base = 0x00
    ks_context.extend_from_slice(psk_id_hash.as_slice());
    ks_context.extend_from_slice(info_hash.as_slice());

    let secret = labeled_extract::<P>(suite, suite, &sid, shared_secret, b"secret", &[]);
    let key = labeled_expand::<P>(
        suite,
        &sid,
        secret.as_slice(),
        b"key",
        &ks_context,
        suite.aead_key_len(),
    )?;
    let nonce_bytes = labeled_expand::<P>(
        suite,
        &sid,
        secret.as_slice(),
        b"base_nonce",
        &ks_context,
        12,
    )?;
    let base_nonce = SecretArray::<12>::from_slice(nonce_bytes.as_slice())?;
    let exporter_secret = labeled_expand::<P>(
        suite,
        &sid,
        secret.as_slice(),
        b"exp",
        &ks_context,
        suite.hash_len(),
    )?;
    Ok((key, base_nonce, exporter_secret))
}

/// RFC 9180 §6.1 `SealBase(pkR, info, aad, pt)`.
pub fn seal_base<P: CryptoProvider>(
    suite: CipherSuite,
    pk_r: &[u8],
    info: &[u8],
    aad: &[u8],
    plaintext: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<HpkeCiphertext> {
    let (kem_output, ss) = encap::<P>(suite, pk_r, rng)?;
    let (key, nonce, _) = key_schedule_base::<P>(suite, ss.as_array(), info)?;
    let ciphertext = P::aead_seal(suite, key.as_slice(), nonce.as_slice(), aad, plaintext)?;
    Ok(HpkeCiphertext {
        kem_output,
        ciphertext,
    })
}

/// RFC 9180 §6.1 `OpenBase(enc, skR, info, aad, ct)` returning zeroized `SecretBytes`.
pub fn open_base<P: CryptoProvider>(
    suite: CipherSuite,
    sk_r: &[u8; 32],
    ct: &HpkeCiphertext,
    info: &[u8],
    aad: &[u8],
) -> Result<SecretBytes> {
    let ss = decap::<P>(suite, sk_r, &ct.kem_output)?;
    let (key, nonce, _) = key_schedule_base::<P>(suite, ss.as_array(), info)?;
    let pt = P::aead_open(suite, key.as_slice(), nonce.as_slice(), aad, &ct.ciphertext)?;
    Ok(SecretBytes::new(pt))
}

/// RFC 9420 §5.1.3 `EncryptContext` encoding for `EncryptWithLabel` / `DecryptWithLabel`.
pub(crate) fn encode_encrypt_context(label: &[u8], context: &[u8]) -> Result<Vec<u8>> {
    let mut w = Writer::with_capacity(12 + label.len() + context.len());
    let mut full_label = Vec::with_capacity(8 + label.len());
    full_label.extend_from_slice(b"MLS 1.0 ");
    full_label.extend_from_slice(label);
    w.write_opaque(&full_label)?;
    w.write_opaque(context)?;
    Ok(w.into_bytes())
}

/// RFC 9420 §5.1.3 `EncryptWithLabel(PublicKey, label, context, plaintext)`.
pub fn encrypt_with_label<P: CryptoProvider>(
    suite: CipherSuite,
    pk_r: &[u8],
    label: &[u8],
    context: &[u8],
    plaintext: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<HpkeCiphertext> {
    let info = encode_encrypt_context(label, context)?;
    seal_base::<P>(suite, pk_r, &info, &[], plaintext, rng)
}

/// RFC 9420 §5.1.3 `DecryptWithLabel(PrivateKey, label, context, kem_output, ciphertext)`.
pub fn decrypt_with_label<P: CryptoProvider>(
    suite: CipherSuite,
    sk_r: &[u8; 32],
    label: &[u8],
    context: &[u8],
    ct: &HpkeCiphertext,
) -> Result<SecretBytes> {
    let info = encode_encrypt_context(label, context)?;
    open_base::<P>(suite, sk_r, ct, &info, &[])
}

/// RFC 9420 §8.3 / §12.4.3.2 External Init Secret sender side:
/// `SetupBaseS(external_pub, "")` + `Export("MLS 1.0 external init secret", Nh)`.
pub fn external_init_sender<P: CryptoProvider>(
    suite: CipherSuite,
    external_pub: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<(Vec<u8>, SecretBytes)> {
    let (kem_output, ss) = encap::<P>(suite, external_pub, rng)?;
    let (_, _, exporter_secret) = key_schedule_base::<P>(suite, ss.as_array(), &[])?;
    let sid = hpke_suite_id(suite);
    let init_secret = labeled_expand::<P>(
        suite,
        &sid,
        exporter_secret.as_slice(),
        b"sec",
        b"MLS 1.0 external init secret",
        suite.hash_len(),
    )?;
    Ok((kem_output, init_secret))
}

/// RFC 9420 §8.3 / §12.4.3.2 External Init Secret receiver side:
/// `SetupBaseR(kem_output, external_priv, "")` + `Export("MLS 1.0 external init secret", Nh)`.
pub fn external_init_receiver<P: CryptoProvider>(
    suite: CipherSuite,
    external_priv: &[u8; 32],
    kem_output: &[u8],
) -> Result<SecretBytes> {
    let ss = decap::<P>(suite, external_priv, kem_output)?;
    let (_, _, exporter_secret) = key_schedule_base::<P>(suite, ss.as_array(), &[])?;
    let sid = hpke_suite_id(suite);
    labeled_expand::<P>(
        suite,
        &sid,
        exporter_secret.as_slice(),
        b"sec",
        b"MLS 1.0 external init secret",
        suite.hash_len(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::crypto::RustCryptoProvider;
    use rand_core::{TryCryptoRng, TryRng};

    struct DetRng(u64);
    impl TryRng for DetRng {
        type Error = core::convert::Infallible;
        fn try_next_u32(&mut self) -> core::result::Result<u32, Self::Error> {
            Ok(self.try_next_u64()? as u32)
        }
        fn try_next_u64(&mut self) -> core::result::Result<u64, Self::Error> {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
            Ok(self.0)
        }
        fn try_fill_bytes(&mut self, dest: &mut [u8]) -> core::result::Result<(), Self::Error> {
            for c in dest.chunks_mut(8) {
                let b = self.try_next_u64()?.to_le_bytes();
                c.copy_from_slice(&b[..c.len()]);
            }
            Ok(())
        }
    }
    impl TryCryptoRng for DetRng {}

    #[test]
    fn hpke_roundtrip_all_4_suites() {
        let mut rng = DetRng(1337);
        for suite in CipherSuite::ALL {
            let (sk, pk) = derive_key_pair::<RustCryptoProvider>(suite, &[0x42u8; 32]).unwrap();
            assert_eq!(pk.len(), suite.hpke_pk_len());
            let ct = encrypt_with_label::<RustCryptoProvider>(
                suite,
                &pk,
                b"UpdatePathNode",
                b"ctx",
                b"secret-path",
                &mut rng,
            )
            .unwrap();
            let pt = decrypt_with_label::<RustCryptoProvider>(
                suite,
                sk.as_array(),
                b"UpdatePathNode",
                b"ctx",
                &ct,
            )
            .unwrap();
            assert_eq!(pt.as_slice(), b"secret-path");

            let (kem_out, init_s) =
                external_init_sender::<RustCryptoProvider>(suite, &pk, &mut rng).unwrap();
            let init_r =
                external_init_receiver::<RustCryptoProvider>(suite, sk.as_array(), &kem_out)
                    .unwrap();
            assert_eq!(init_s.as_slice(), init_r.as_slice());
        }
    }
}
