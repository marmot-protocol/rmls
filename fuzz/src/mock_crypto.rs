//! Fuzz-only deterministic fast mock `CryptoProvider` (`FastMockCryptoProvider`).
//!
//! NEVER lives in `rmls` production `src/`. Preserves exact RFC 9420 / PQ-08 byte sizes for
//! keys, signatures, HPKE ciphertexts, hashes, and AEAD tags while replacing heavy elliptic-curve
//! and lattice arithmetic with an unrolled 4-lane 64-bit mixer (~10x faster per worker under ASan
//! on PQ suite `0x0020`, ~109 exec/s per worker / 653 exec/s across 6 workers with `-s none -a`,
//! and ~183 exec/s per worker / 1,099 exec/s across 6 workers with `-s none -O`) while still enforcing:
//! - Exact key, signature, ciphertext, and hash lengths per cipher suite
//! - X25519 small-order public key rejection and DH commutativity
//! - FIPS 203 §7.2 ML-KEM-768 encapsulation key validation and tamper-sensitive decapsulation
//! - AEAD key/nonce/AAD/ciphertext tag authentication
//! - Streaming-equivalent HMAC-SHA256 for Snapshot v2 and StagedCommit MAC checks
//! - Key/message/suite-bound signature verification (any bit flip fails `verify_raw`)

use rand_core::CryptoRng;
use rmls::crypto::{CryptoProvider, validate_mlkem768_pk_direct, validate_x25519_pk};
use rmls::types::{CipherSuite, Error, Result, SecretArray, SecretBytes};

const K0: u64 = 0x9e37_79b9_7f4a_7c15;
const K1: u64 = 0xbf58_476d_1ce4_e5b9;
const K2: u64 = 0x94d0_49bb_1331_11eb;
const K3: u64 = 0xd6e8_feb8_6659_fd93;

#[inline]
fn splitmix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(K1);
    x = (x ^ (x >> 27)).wrapping_mul(K2);
    x ^ (x >> 31)
}

/// Ultra-fast 4-lane 64-bit ARX/multiply mixer (32 bytes per loop step) for fuzzing only.
struct FastHasher {
    s: [u64; 4],
}

/// Streaming 32-byte-buffered wrapper around `FastHasher` so arbitrarily split chunk lists
/// (e.g. `[a, b, &[]]` vs `[a || b]`) hash identically, matching real streaming HMAC-SHA256.
struct StreamingFastHasher {
    inner: FastHasher,
    buf: [u8; 32],
    buf_len: usize,
    total_len: u64,
}

impl StreamingFastHasher {
    #[inline]
    fn new(domain: &[u8], key: &[u8]) -> Self {
        let mut inner = FastHasher::new(domain);
        inner.absorb_framed(key);
        Self {
            inner,
            buf: [0u8; 32],
            buf_len: 0,
            total_len: 0,
        }
    }

    #[inline]
    fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (32 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 32 {
                self.inner.absorb(&self.buf);
                self.buf_len = 0;
            }
        }
        let (blocks, rem) = data.as_chunks::<32>();
        if !blocks.is_empty() {
            let whole_len = blocks.len() * 32;
            self.inner.absorb(&data[..whole_len]);
        }
        if !rem.is_empty() {
            self.buf[..rem.len()].copy_from_slice(rem);
            self.buf_len = rem.len();
        }
    }

    #[inline]
    fn finish_32(mut self) -> [u8; 32] {
        if self.buf_len > 0 {
            self.inner.absorb(&self.buf[..self.buf_len]);
        }
        self.inner.absorb_u64(self.total_len);
        self.inner.squeeze_32()
    }
}

impl FastHasher {
    #[inline]
    fn new(domain: &[u8]) -> Self {
        let mut h = Self {
            s: [
                0x243f_6a88_85a3_08d3,
                0x1319_8a2e_0370_7344,
                0xa409_3822_299f_31d0,
                0x082e_fa98_ec4e_6c89,
            ],
        };
        h.absorb_framed(domain);
        h
    }

    #[inline]
    fn absorb(&mut self, data: &[u8]) {
        let (blocks, mut rem) = data.as_chunks::<32>();
        let [mut a, mut b, mut c, mut d] = self.s;
        for blk in blocks {
            let w0 = u64::from_le_bytes(blk[0..8].try_into().unwrap());
            let w1 = u64::from_le_bytes(blk[8..16].try_into().unwrap());
            let w2 = u64::from_le_bytes(blk[16..24].try_into().unwrap());
            let w3 = u64::from_le_bytes(blk[24..32].try_into().unwrap());
            a = a.wrapping_add(w0).wrapping_mul(K0).rotate_left(29);
            b = b.wrapping_add(w1).wrapping_mul(K1).rotate_left(31);
            c = c.wrapping_add(w2).wrapping_mul(K2).rotate_left(27);
            d = d.wrapping_add(w3).wrapping_mul(K3).rotate_left(33);
        }
        while rem.len() >= 8 {
            let w = u64::from_le_bytes(rem[..8].try_into().unwrap());
            a = (a ^ w).wrapping_mul(K0).rotate_left(29);
            b = b.wrapping_add(a);
            rem = &rem[8..];
        }
        if !rem.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rem.len()].copy_from_slice(rem);
            let w = u64::from_le_bytes(tail) ^ ((rem.len() as u64) << 56);
            c = (c ^ w).wrapping_mul(K2).rotate_left(27);
            d = d.wrapping_add(c);
        }
        self.s = [a, b, c, d];
    }

    #[inline]
    fn absorb_zeros(&mut self, len: usize) {
        let mut n = len;
        let [mut a, mut b, mut c, mut d] = self.s;
        while n >= 32 {
            a = a.wrapping_mul(K0).rotate_left(29);
            b = b.wrapping_mul(K1).rotate_left(31);
            c = c.wrapping_mul(K2).rotate_left(27);
            d = d.wrapping_mul(K3).rotate_left(33);
            n -= 32;
        }
        while n >= 8 {
            a = a.wrapping_mul(K0).rotate_left(29);
            b = b.wrapping_add(a);
            n -= 8;
        }
        if n > 0 {
            let w = (n as u64) << 56;
            c = (c ^ w).wrapping_mul(K2).rotate_left(27);
            d = d.wrapping_add(c);
        }
        self.s = [a, b, c, d];
    }

    #[inline]
    fn absorb_u64(&mut self, v: u64) {
        self.s[0] = (self.s[0] ^ v).wrapping_mul(K0).rotate_left(29);
        self.s[1] = self.s[1].wrapping_add(self.s[0]);
    }

    #[inline]
    fn absorb_framed(&mut self, data: &[u8]) {
        self.absorb_u64(data.len() as u64);
        self.absorb(data);
    }

    #[inline]
    fn finalize_state(&mut self) {
        let [mut a, mut b, mut c, mut d] = self.s;
        a ^= c.rotate_left(17);
        b ^= d.rotate_left(23);
        c = c.wrapping_add(a).wrapping_mul(K1);
        d = d.wrapping_add(b).wrapping_mul(K2);
        a = splitmix(a ^ d);
        b = splitmix(b ^ c);
        c = splitmix(c ^ a);
        d = splitmix(d ^ b);
        self.s = [a, b, c, d];
    }

    #[inline]
    fn squeeze_into(mut self, out: &mut [u8]) {
        self.finalize_state();
        let mut ctr = 0u64;
        for chunk in out.chunks_mut(32) {
            let w0 = splitmix(self.s[0].wrapping_add(ctr));
            let w1 = splitmix(self.s[1].wrapping_add(ctr.wrapping_mul(K0)));
            let w2 = splitmix(self.s[2].wrapping_add(ctr.wrapping_mul(K1)));
            let w3 = splitmix(self.s[3].wrapping_add(ctr.wrapping_mul(K2)));
            ctr = ctr.wrapping_add(1);
            let mut block = [0u8; 32];
            block[0..8].copy_from_slice(&w0.to_le_bytes());
            block[8..16].copy_from_slice(&w1.to_le_bytes());
            block[16..24].copy_from_slice(&w2.to_le_bytes());
            block[24..32].copy_from_slice(&w3.to_le_bytes());
            chunk.copy_from_slice(&block[..chunk.len()]);
        }
    }

    #[inline]
    fn squeeze_32(mut self) -> [u8; 32] {
        self.finalize_state();
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&self.s[0].to_le_bytes());
        out[8..16].copy_from_slice(&self.s[1].to_le_bytes());
        out[16..24].copy_from_slice(&self.s[2].to_le_bytes());
        out[24..32].copy_from_slice(&self.s[3].to_le_bytes());
        out
    }

    #[inline]
    fn squeeze_16(mut self) -> [u8; 16] {
        self.finalize_state();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&self.s[0].to_le_bytes());
        out[8..16].copy_from_slice(&self.s[1].to_le_bytes());
        out
    }
}

#[inline]
fn hash_32(domain: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut h = FastHasher::new(domain);
    for p in parts {
        h.absorb_framed(p);
    }
    h.squeeze_32()
}

#[inline]
fn xor_keystream(suite: CipherSuite, key: &[u8], nonce: &[u8], dst: &mut [u8], src: &[u8]) {
    let mut kh = FastHasher::new(b"aead_ks");
    kh.absorb_u64(u64::from(suite.id()));
    kh.absorb_framed(key);
    kh.absorb_framed(nonce);
    kh.finalize_state();
    let [s0, s1, s2, s3] = kh.s;
    let mut ctr = 0u64;
    let (dst_chunks, d_rem) = dst.as_chunks_mut::<32>();
    let (src_chunks, s_rem) = src.as_chunks::<32>();
    for (dc, sc) in dst_chunks.iter_mut().zip(src_chunks.iter()) {
        let k0 = splitmix(s0.wrapping_add(ctr));
        let k1 = splitmix(s1.wrapping_add(ctr ^ K0));
        let k2 = splitmix(s2.wrapping_add(ctr ^ K1));
        let k3 = splitmix(s3.wrapping_add(ctr ^ K2));
        ctr = ctr.wrapping_add(1);
        let p0 = u64::from_le_bytes(sc[0..8].try_into().unwrap());
        let p1 = u64::from_le_bytes(sc[8..16].try_into().unwrap());
        let p2 = u64::from_le_bytes(sc[16..24].try_into().unwrap());
        let p3 = u64::from_le_bytes(sc[24..32].try_into().unwrap());
        dc[0..8].copy_from_slice(&(p0 ^ k0).to_le_bytes());
        dc[8..16].copy_from_slice(&(p1 ^ k1).to_le_bytes());
        dc[16..24].copy_from_slice(&(p2 ^ k2).to_le_bytes());
        dc[24..32].copy_from_slice(&(p3 ^ k3).to_le_bytes());
    }
    if !d_rem.is_empty() {
        let mut ks = [0u8; 32];
        ks[0..8].copy_from_slice(&splitmix(s0.wrapping_add(ctr)).to_le_bytes());
        ks[8..16].copy_from_slice(&splitmix(s1.wrapping_add(ctr ^ K0)).to_le_bytes());
        ks[16..24].copy_from_slice(&splitmix(s2.wrapping_add(ctr ^ K1)).to_le_bytes());
        ks[24..32].copy_from_slice(&splitmix(s3.wrapping_add(ctr ^ K2)).to_le_bytes());
        for ((d, &s), &k) in d_rem.iter_mut().zip(s_rem.iter()).zip(ks.iter()) {
            *d = s ^ k;
        }
    }
}

/// Compute the 32-byte tag of a mock ML-KEM-768 encapsulation key without allocating 1,184 bytes.
#[inline]
fn mlkem_ek_hash_from_seed(seed64: &[u8; 64]) -> [u8; 32] {
    let rho = hash_32(b"mlkem_rho", &[seed64]);
    let mut head = hash_32(b"mlkem_head", &[&rho]);
    for chunk in head.as_chunks_mut::<3>().0 {
        chunk[1] &= 0x77;
        chunk[2] &= 0x7f;
    }
    let mut ek = [0u8; 1184];
    ek[..30].copy_from_slice(&head[..30]);
    ek[1152..1184].copy_from_slice(&rho);
    hash_32(b"mlkem_ek", &[&ek])
}

/// Fast, deterministic mock `CryptoProvider` for fuzzing only.
pub struct FastMockCryptoProvider;

impl CryptoProvider for FastMockCryptoProvider {
    const USES_STANDARD_SIG: bool = false;

    fn hash(suite: CipherSuite, data: &[u8]) -> Vec<u8> {
        let mut h = FastHasher::new(b"hash");
        h.absorb_u64(u64::from(suite.id()));
        h.absorb_framed(data);
        let mut out = vec![0u8; suite.hash_len()];
        h.squeeze_into(&mut out);
        out
    }

    fn hmac(suite: CipherSuite, key: &[u8], data: &[u8]) -> Result<Vec<u8>> {
        let mut h = FastHasher::new(b"hmac");
        h.absorb_u64(u64::from(suite.id()));
        h.absorb_framed(key);
        h.absorb_framed(data);
        let mut out = vec![0u8; suite.hash_len()];
        h.squeeze_into(&mut out);
        Ok(out)
    }

    fn hmac_sha256_chunks(key: &[u8], chunks: &[&[u8]]) -> Result<[u8; 32]> {
        let mut h = StreamingFastHasher::new(b"hmac_chunks", key);
        for c in chunks {
            h.update(c);
        }
        Ok(h.finish_32())
    }

    fn hkdf_extract(suite: CipherSuite, salt: &[u8], ikm: &[u8]) -> SecretBytes {
        let mut h = FastHasher::new(b"hkdf_extract");
        h.absorb_u64(u64::from(suite.id()));
        h.absorb_framed(salt);
        h.absorb_framed(ikm);
        let mut out = SecretBytes::zeroed(suite.hash_len());
        h.squeeze_into(out.as_mut_slice());
        out
    }

    fn hkdf_expand(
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
        let mut h = FastHasher::new(b"hkdf_expand");
        h.absorb_u64(u64::from(suite.id()));
        h.absorb_u64(out_len as u64);
        h.absorb_framed(prk);
        h.absorb_framed(info);
        h.squeeze_into(out.as_mut_slice());
        Ok(out)
    }

    fn aead_seal(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        plaintext: &[u8],
    ) -> Result<Vec<u8>> {
        if key.len() != suite.aead_key_len() || nonce.len() != 12 {
            return Err(Error::InvalidKeyLength);
        }
        let mut out = vec![0u8; plaintext.len() + 16];
        let body = &mut out[..plaintext.len()];
        xor_keystream(suite, key, nonce, body, plaintext);
        let mut tag_h = FastHasher::new(b"aead_tag");
        tag_h.absorb_u64(u64::from(suite.id()));
        tag_h.absorb_framed(key);
        tag_h.absorb_framed(nonce);
        tag_h.absorb_framed(aad);
        tag_h.absorb_framed(body);
        let tag = tag_h.squeeze_16();
        out[plaintext.len()..].copy_from_slice(&tag);
        Ok(out)
    }

    fn aead_open(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        ciphertext: &[u8],
    ) -> Result<Vec<u8>> {
        if key.len() != suite.aead_key_len() || nonce.len() != 12 || ciphertext.len() < 16 {
            return Err(Error::DecryptionFailed);
        }
        let split = ciphertext.len() - 16;
        let body = &ciphertext[..split];
        let tag = &ciphertext[split..];

        let mut tag_h = FastHasher::new(b"aead_tag");
        tag_h.absorb_u64(u64::from(suite.id()));
        tag_h.absorb_framed(key);
        tag_h.absorb_framed(nonce);
        tag_h.absorb_framed(aad);
        tag_h.absorb_framed(body);
        let expected_tag = tag_h.squeeze_16();
        if expected_tag.as_slice() != tag {
            return Err(Error::DecryptionFailed);
        }

        let mut pt = vec![0u8; split];
        xor_keystream(suite, key, nonce, &mut pt, body);
        Ok(pt)
    }

    fn x25519_public(sk: &[u8; 32]) -> [u8; 32] {
        let mut pk = hash_32(b"x25519_pk", &[sk]);
        // Keep top bits in 0x20..=0x3f so pk never matches any of the 7 small-order points.
        pk[31] = (pk[31] & 0x3f) | 0x20;
        pk
    }

    fn x25519_dh(sk: &[u8; 32], pk: &[u8; 32]) -> Result<SecretArray<32>> {
        validate_x25519_pk(pk)?;
        let my_pk = Self::x25519_public(sk);
        let (lo, hi) = if my_pk <= *pk {
            (&my_pk[..], &pk[..])
        } else {
            (&pk[..], &my_pk[..])
        };
        Ok(SecretArray::new(hash_32(b"x25519_dh", &[lo, hi])))
    }

    fn mlkem768_pk_from_seed(seed64: &[u8; 64]) -> Vec<u8> {
        let rho = hash_32(b"mlkem_rho", &[seed64]);
        let mut head = hash_32(b"mlkem_head", &[&rho]);
        // Mask packed 12-bit coefficients in head so every coefficient is < 2048 < 3329.
        for chunk in head.as_chunks_mut::<3>().0 {
            chunk[1] &= 0x77;
            chunk[2] &= 0x7f;
        }
        let mut ek = vec![0u8; 1184];
        ek[..30].copy_from_slice(&head[..30]);
        ek[1152..1184].copy_from_slice(&rho);
        ek
    }

    fn mlkem768_validate_pk(ek: &[u8]) -> Result<()> {
        validate_mlkem768_pk_direct(ek)
    }

    fn mlkem768_encaps(ek: &[u8], seed32: &[u8; 32]) -> Result<(Vec<u8>, SecretArray<32>)> {
        Self::mlkem768_validate_pk(ek)?;
        let ek_hash = hash_32(b"mlkem_ek", &[ek]);
        let ct_tag = hash_32(b"mlkem_ct", &[&ek_hash, seed32]);
        let mut ct = vec![0u8; 1088];
        ct[..32].copy_from_slice(seed32);
        ct[32..64].copy_from_slice(&ct_tag);
        let ss = hash_32(b"mlkem_ss", &[&ek_hash, &ct]);
        Ok((ct, SecretArray::new(ss)))
    }

    fn mlkem768_decaps(seed64: &[u8; 64], ct: &[u8]) -> Result<SecretArray<32>> {
        if ct.len() != 1088 {
            return Err(Error::DecryptionFailed);
        }
        let ek_hash = mlkem_ek_hash_from_seed(seed64);
        let ss = hash_32(b"mlkem_ss", &[&ek_hash, ct]);
        Ok(SecretArray::new(ss))
    }

    fn sig_public_key(suite: CipherSuite, seed32: &[u8; 32]) -> Vec<u8> {
        let mut tag = hash_32(b"sig_pk", &[&suite.id().to_be_bytes(), seed32]);
        tag[0] |= 0x01;
        let mut pk = vec![0u8; suite.sig_pk_len()];
        pk[..32].copy_from_slice(&tag);
        pk
    }

    fn validate_sig_key(suite: CipherSuite, pk: &[u8]) -> Result<()> {
        if pk.len() != suite.sig_pk_len() || pk.iter().all(|&b| b == 0) {
            return Err(Error::InvalidPublicKey);
        }
        Ok(())
    }

    fn sign_raw(
        suite: CipherSuite,
        seed32: &[u8; 32],
        msg: &[u8],
        _rng: &mut impl CryptoRng,
    ) -> Result<Vec<u8>> {
        let mut pk_head = hash_32(b"sig_pk", &[&suite.id().to_be_bytes(), seed32]);
        pk_head[0] |= 0x01;
        let pk_len = suite.sig_pk_len();
        let mut h = FastHasher::new(b"sig_tag");
        h.absorb_framed(&suite.id().to_be_bytes());
        h.absorb_u64(pk_len as u64);
        h.absorb(&pk_head);
        h.absorb_zeros(pk_len - 32);
        h.absorb_framed(msg);
        let tag = h.squeeze_32();
        let mut sig = vec![0u8; suite.sig_len()];
        sig[..32].copy_from_slice(&tag);
        Ok(sig)
    }

    fn verify_raw(suite: CipherSuite, pk: &[u8], msg: &[u8], sig: &[u8]) -> Result<()> {
        Self::validate_sig_key(suite, pk)?;
        if sig.len() != suite.sig_len() {
            return Err(Error::InvalidSignature);
        }
        let mut h = FastHasher::new(b"sig_tag");
        h.absorb_framed(&suite.id().to_be_bytes());
        h.absorb_framed(pk);
        h.absorb_framed(msg);
        let expected = h.squeeze_32();
        if sig[..32] == expected && sig[32..].iter().all(|&b| b == 0) {
            Ok(())
        } else {
            Err(Error::InvalidSignature)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::FuzzRng;
    use rmls::hpke;

    #[test]
    fn fast_mock_crypto_sizes_and_contracts_all_suites() {
        let mut rng = FuzzRng(0x1234_5678);
        let seed_a = [0x11u8; 32];
        let seed_b = [0x22u8; 32];
        for suite in CipherSuite::ALL {
            assert_eq!(
                FastMockCryptoProvider::hash(suite, b"abc").len(),
                suite.hash_len()
            );
            let pk = FastMockCryptoProvider::sig_public_key(suite, &seed_a);
            assert_eq!(pk.len(), suite.sig_pk_len());
            assert!(FastMockCryptoProvider::validate_sig_key(suite, &pk).is_ok());
            assert!(
                FastMockCryptoProvider::validate_sig_key(suite, &vec![0u8; suite.sig_pk_len()])
                    .is_err()
            );

            let sig = FastMockCryptoProvider::sign_raw(suite, &seed_a, b"msg", &mut rng).unwrap();
            assert_eq!(sig.len(), suite.sig_len());
            assert!(FastMockCryptoProvider::verify_raw(suite, &pk, b"msg", &sig).is_ok());
            assert!(FastMockCryptoProvider::verify_raw(suite, &pk, b"bad", &sig).is_err());

            let mut bad_sig = sig.clone();
            let last = bad_sig.len() - 1;
            bad_sig[last] ^= 1;
            assert!(FastMockCryptoProvider::verify_raw(suite, &pk, b"msg", &bad_sig).is_err());

            let pk_b = FastMockCryptoProvider::sig_public_key(suite, &seed_b);
            assert!(FastMockCryptoProvider::verify_raw(suite, &pk_b, b"msg", &sig).is_err());

            // AEAD roundtrip + tamper checks
            let key = vec![0x33u8; suite.aead_key_len()];
            let nonce = [0x44u8; 12];
            let ct =
                FastMockCryptoProvider::aead_seal(suite, &key, &nonce, b"aad", b"hello").unwrap();
            assert_eq!(ct.len(), 5 + 16);
            assert_eq!(
                FastMockCryptoProvider::aead_open(suite, &key, &nonce, b"aad", &ct).unwrap(),
                b"hello"
            );
            assert!(FastMockCryptoProvider::aead_open(suite, &key, &nonce, b"bad", &ct).is_err());
            let mut bad_ct = ct.clone();
            bad_ct[0] ^= 1;
            assert!(
                FastMockCryptoProvider::aead_open(suite, &key, &nonce, b"aad", &bad_ct).is_err()
            );

            // Full HPKE roundtrip (both X25519 and X-Wing!)
            let (sk, hpk) = hpke::derive_key_pair::<FastMockCryptoProvider>(suite, &seed_a).unwrap();
            assert_eq!(hpk.len(), suite.hpke_pk_len());
            assert!(hpke::validate_public_key::<FastMockCryptoProvider>(suite, &hpk).is_ok());
            let hct = hpke::encrypt_with_label::<FastMockCryptoProvider>(
                suite,
                &hpk,
                b"Test",
                b"ctx",
                b"secret",
                &mut rng,
            )
            .unwrap();
            assert_eq!(hct.kem_output.len(), suite.hpke_ct_len());
            let hpt = hpke::decrypt_with_label::<FastMockCryptoProvider>(
                suite,
                sk.as_array(),
                b"Test",
                b"ctx",
                &hct,
            )
            .unwrap();
            assert_eq!(hpt.as_slice(), b"secret");
            let (wrong_sk, _) =
                hpke::derive_key_pair::<FastMockCryptoProvider>(suite, &seed_b).unwrap();
            assert!(
                hpke::decrypt_with_label::<FastMockCryptoProvider>(
                    suite,
                    wrong_sk.as_array(),
                    b"Test",
                    b"ctx",
                    &hct
                )
                .is_err()
            );
        }

        // X25519 commutativity and small-order rejection
        let pa = FastMockCryptoProvider::x25519_public(&seed_a);
        let pb = FastMockCryptoProvider::x25519_public(&seed_b);
        let dh_ab = FastMockCryptoProvider::x25519_dh(&seed_a, &pb).unwrap();
        let dh_ba = FastMockCryptoProvider::x25519_dh(&seed_b, &pa).unwrap();
        assert_eq!(dh_ab.as_slice(), dh_ba.as_slice());
        assert!(FastMockCryptoProvider::x25519_dh(&seed_a, &[0u8; 32]).is_err());

        // ML-KEM-768 validation & roundtrip
        let s64 = [0x55u8; 64];
        let s32 = [0x66u8; 32];
        let ek = FastMockCryptoProvider::mlkem768_pk_from_seed(&s64);
        assert!(FastMockCryptoProvider::mlkem768_validate_pk(&ek).is_ok());
        let (ct, ss1) = FastMockCryptoProvider::mlkem768_encaps(&ek, &s32).unwrap();
        let ss2 = FastMockCryptoProvider::mlkem768_decaps(&s64, &ct).unwrap();
        assert_eq!(ss1.as_slice(), ss2.as_slice());
        let mut bad_ct = ct.clone();
        bad_ct[500] ^= 0x01;
        let ss_bad = FastMockCryptoProvider::mlkem768_decaps(&s64, &bad_ct).unwrap();
        assert_ne!(ss1.as_slice(), ss_bad.as_slice());

        // Streaming equivalence for hmac_sha256_chunks (including empty trailing AAD slice)
        let key = [0x42u8; 32];
        let payload = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ!!";
        let aad_len = 0u64.to_be_bytes();
        let combined = [payload.as_slice(), &aad_len].concat();
        let mac_two =
            FastMockCryptoProvider::hmac_sha256_chunks(&key, &[payload, &aad_len]).unwrap();
        let mac_three =
            FastMockCryptoProvider::hmac_sha256_chunks(&key, &[payload, &aad_len, &[]]).unwrap();
        let mac_one = FastMockCryptoProvider::hmac_sha256_chunks(&key, &[&combined]).unwrap();
        let mac_split = FastMockCryptoProvider::hmac_sha256_chunks(
            &key,
            &[&payload[..7], &payload[7..35], &payload[35..], &aad_len],
        )
        .unwrap();
        assert_eq!(mac_two, mac_three);
        assert_eq!(mac_two, mac_one);
        assert_eq!(mac_two, mac_split);
        let mac_diff_aad =
            FastMockCryptoProvider::hmac_sha256_chunks(&key, &[payload, &1u64.to_be_bytes(), b"x"])
                .unwrap();
        assert_ne!(mac_two, mac_diff_aad);
    }
}
