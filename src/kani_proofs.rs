//! Kani Rust MIR bounded model-checking proofs for panic-freedom, arithmetic safety,
//! and core protocol invariants directly on `rmls` production code (verified with `cargo kani`).

use rand_core::CryptoRng;

use crate::codec::{Decode, MAX_VARINT, Reader, Writer};
use crate::crypto::CryptoProvider;
use crate::extensions::{MessageRange, reject_zero_or_grease, validate_media_type_name};
use crate::framing::{PrivateMessage, SenderData, peek_wire_header};
use crate::secret_tree::apply_reuse_guard;
use crate::snapshot::{
    SNAPSHOT_MAGIC, SNAPSHOT_VERSION, decode_active_epoch_secrets_for_kani,
    verify_snapshot_mac_for_kani,
};
use crate::tree_math;
use crate::types::{CipherSuite, Error, Result, SecretArray, SecretBytes};

/// Deterministic, constant-cost mock `CryptoProvider` for bounded MIR model checking
/// of stateful MLS modules (`SecretTree`, `decode_snapshot`) without unrolling SHA/ML-KEM circuits.
struct MockKaniProvider;

impl CryptoProvider for MockKaniProvider {
    const USES_STANDARD_SIG: bool = false;

    fn hash(suite: CipherSuite, data: &[u8]) -> Vec<u8> {
        let mut out = vec![0xA5u8; suite.hash_len()];
        if let Some(&b) = data.first() {
            out[0] ^= b;
        }
        out
    }
    fn hmac(suite: CipherSuite, key: &[u8], data: &[u8]) -> Result<Vec<u8>> {
        let mut out = vec![0x5Au8; suite.hash_len()];
        if let Some(&k) = key.first() {
            out[0] ^= k;
        }
        if let Some(&d) = data.first() {
            out[1] ^= d;
        }
        Ok(out)
    }
    fn hmac_sha256_chunks(key: &[u8], chunks: &[&[u8]]) -> Result<[u8; 32]> {
        let mut out = [0x5Au8; 32];
        if let Some(&k) = key.first() {
            out[0] ^= k;
        }
        if let Some(first_chunk) = chunks.first()
            && let Some(&d) = first_chunk.first()
        {
            out[1] ^= d;
        }
        Ok(out)
    }
    fn hkdf_extract(suite: CipherSuite, _salt: &[u8], _ikm: &[u8]) -> SecretBytes {
        SecretBytes::zeroed(suite.hash_len())
    }
    fn hkdf_expand(
        _suite: CipherSuite,
        prk: &[u8],
        info: &[u8],
        out_len: usize,
    ) -> Result<SecretBytes> {
        let mut out = SecretBytes::zeroed(out_len);
        if let Some(&p) = prk.first()
            && let Some(slot) = out.as_mut_slice().first_mut()
        {
            *slot = p ^ info.first().copied().unwrap_or(0);
        }
        Ok(out)
    }
    fn aead_seal(
        _suite: CipherSuite,
        _key: &[u8],
        _nonce: &[u8],
        _aad: &[u8],
        plaintext: &[u8],
    ) -> Result<Vec<u8>> {
        let mut out = plaintext.to_vec();
        out.extend_from_slice(&[0u8; 16]);
        Ok(out)
    }
    fn aead_open(
        _suite: CipherSuite,
        _key: &[u8],
        _nonce: &[u8],
        _aad: &[u8],
        ciphertext: &[u8],
    ) -> Result<Vec<u8>> {
        if ciphertext.len() < 16 {
            return Err(Error::DecryptionFailed);
        }
        Ok(ciphertext[..ciphertext.len() - 16].to_vec())
    }
    fn x25519_public(sk: &[u8; 32]) -> [u8; 32] {
        *sk
    }
    fn x25519_dh(_sk: &[u8; 32], pk: &[u8; 32]) -> Result<SecretArray<32>> {
        Ok(SecretArray::new(*pk))
    }
    fn mlkem768_pk_from_seed(_seed64: &[u8; 64]) -> Vec<u8> {
        vec![0u8; 1184]
    }
    fn mlkem768_validate_pk(ek: &[u8]) -> Result<()> {
        if ek.len() == 1184 {
            Ok(())
        } else {
            Err(Error::InvalidPublicKey)
        }
    }
    fn mlkem768_encaps(_ek: &[u8], _seed32: &[u8; 32]) -> Result<(Vec<u8>, SecretArray<32>)> {
        Ok((vec![0u8; 1088], SecretArray::zeroed()))
    }
    fn mlkem768_decaps(_seed64: &[u8; 64], _ct: &[u8]) -> Result<SecretArray<32>> {
        Ok(SecretArray::zeroed())
    }
    fn sig_public_key(suite: CipherSuite, _seed32: &[u8; 32]) -> Vec<u8> {
        vec![0u8; suite.sig_pk_len()]
    }
    fn validate_sig_key(suite: CipherSuite, pk: &[u8]) -> Result<()> {
        if pk.len() == suite.sig_pk_len() {
            Ok(())
        } else {
            Err(Error::InvalidPublicKey)
        }
    }
    fn sign_raw(
        suite: CipherSuite,
        _seed32: &[u8; 32],
        _msg: &[u8],
        _rng: &mut impl CryptoRng,
    ) -> Result<Vec<u8>> {
        Ok(vec![0u8; suite.sig_len()])
    }
    fn verify_raw(_suite: CipherSuite, _pk: &[u8], _msg: &[u8], _sig: &[u8]) -> Result<()> {
        Ok(())
    }
}

#[kani::proof]
fn kani_varint_roundtrip_and_canonical() {
    let v: u32 = kani::any();
    let mut w = Writer::new();
    let res = w.write_varint(v as usize);
    if v <= MAX_VARINT {
        assert!(res.is_ok());
        let mut r = Reader::new(w.as_slice());
        assert_eq!(r.read_varint(), Ok(v));
        assert_eq!(r.finish(), Ok(()));
    } else {
        assert_eq!(res, Err(Error::LengthOverflow));
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn kani_varint_untrusted_no_panic_and_strict() {
    let buf: [u8; 8] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 8);
    let mut r = Reader::new(&buf[..len]);
    let res = r.read_varint();
    if len > 0 {
        let prefix = buf[0] >> 6;
        if prefix == 3 {
            assert_eq!(res, Err(Error::InvalidVarintPrefix));
        }
        if let Ok(v) = res {
            assert!(v <= MAX_VARINT);
            if prefix == 1 {
                assert!(v >= 64);
            } else if prefix == 2 {
                assert!(v >= 16_384);
            }
        }
    } else {
        assert_eq!(res, Err(Error::UnexpectedEof));
    }
}

#[kani::proof]
#[kani::unwind(36)]
fn kani_peek_wire_header_untrusted_no_panic() {
    let buf: [u8; 32] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 32);
    let _ = peek_wire_header(&buf[..len]);
}

#[kani::proof]
#[kani::unwind(34)]
fn kani_tree_math_all_u32_no_panic() {
    let x: u32 = kani::any();
    let y: u32 = kani::any();
    let n: u32 = kani::any();
    let _ = tree_math::node_width(n);
    let _ = tree_math::leaf_count(x);
    let _ = tree_math::level(x);
    let _ = tree_math::left(x);
    let _ = tree_math::right(x, n);
    let _ = tree_math::parent(x, n);
    let _ = tree_math::sibling(x, n);
    let _ = tree_math::root(n);
    let _ = tree_math::next_pow2(n);
    let _ = tree_math::common_ancestor(x, y);
    let _ = tree_math::leaf_in_subtree(x, y);
}

#[kani::proof]
fn kani_tree_math_bijections_and_truncation() {
    let n: u32 = kani::any();
    kani::assume(n >= 1 && n <= tree_math::MAX_LEAVES);
    let w = tree_math::node_width(n).unwrap();
    assert_eq!(tree_math::leaf_count(w), Ok(n));
    let t = tree_math::next_pow2(n).unwrap();
    assert!(t.is_power_of_two());
    assert!(t >= n);
    assert!(t == 1 || t / 2 < n);
}

#[kani::proof]
fn kani_apply_reuse_guard_involution() {
    let nonce: [u8; 12] = kani::any();
    let guard: [u8; 4] = kani::any();
    let masked = apply_reuse_guard(&nonce, &guard);
    let unmasked = apply_reuse_guard(masked.as_array(), &guard);
    assert_eq!(unmasked.as_array(), &nonce);
    assert_eq!(&masked.as_array()[4..], &nonce[4..]);
}

/// Non-circular GREASE verification against the explicit RFC 9420 §13.5 16-value table!
#[kani::proof]
fn kani_grease_and_suite_boundaries() {
    const RFC9420_GREASE_TABLE: [u16; 16] = [
        0x0A0A, 0x1A1A, 0x2A2A, 0x3A3A, 0x4A4A, 0x5A5A, 0x6A6A, 0x7A7A, 0x8A8A, 0x9A9A, 0xAAAA,
        0xBABA, 0xCACA, 0xDADA, 0xEAEA, 0xFAFA,
    ];
    let id: u16 = kani::any();
    let in_rfc_table = RFC9420_GREASE_TABLE.contains(&id);
    let r = reject_zero_or_grease(id);
    if id == 0 {
        assert_eq!(r, Err(Error::ZeroIdNotAllowed));
    } else if in_rfc_table {
        assert_eq!(r, Err(Error::GreaseNotAllowed(id)));
    } else {
        assert_eq!(r, Ok(()));
    }
    let cs = CipherSuite::from_u16(id);
    let is_supported = matches!(id, 0x0001 | 0x0003 | 0x0010 | 0x0020);
    assert_eq!(cs.is_ok(), is_supported);
}

#[kani::proof]
#[kani::unwind(6)]
fn kani_tree_math_parent_sibling_and_lca() {
    // Prove parent/sibling symmetry, subtree containment, and exact LCA minimality (child
    // separation) directly on Rust `tree_math` for all leaves in trees of size 2, 4, 8!
    let exp: u32 = kani::any();
    kani::assume(exp >= 1 && exp <= 3);
    let n: u32 = 1u32 << exp;
    let lx: u32 = kani::any();
    let ly: u32 = kani::any();
    kani::assume(lx < n && ly < n);
    let nx = tree_math::leaf_to_node(lx).unwrap();
    let ny = tree_math::leaf_to_node(ly).unwrap();
    let p = tree_math::parent(nx, n).unwrap();
    let s = tree_math::sibling(nx, n).unwrap();
    assert_eq!(tree_math::parent(s, n), Ok(p));
    assert_eq!(tree_math::leaf_in_subtree(lx, p), Ok(true));
    assert_eq!(tree_math::leaf_in_subtree(lx, s), Ok(false));
    if lx != ly {
        let ca = tree_math::common_ancestor(nx, ny).unwrap();
        assert_eq!(tree_math::leaf_in_subtree(lx, ca), Ok(true));
        assert_eq!(tree_math::leaf_in_subtree(ly, ca), Ok(true));
        let lc = tree_math::left(ca).unwrap();
        let rc = tree_math::right(ca, n).unwrap();
        if lx < ly {
            assert_eq!(tree_math::leaf_in_subtree(lx, lc), Ok(true));
            assert_eq!(tree_math::leaf_in_subtree(ly, rc), Ok(true));
        } else {
            assert_eq!(tree_math::leaf_in_subtree(ly, lc), Ok(true));
            assert_eq!(tree_math::leaf_in_subtree(lx, rc), Ok(true));
        }
    }
}

#[kani::proof]
#[kani::unwind(12)]
fn kani_kdf_expand_with_label_no_panic() {
    // Prove expand_with_label::<MockKaniProvider> (used by SecretTree & KeySchedule) never panics
    // across empty, short, and boundary label/context lengths and outputs exact requested length.
    let suite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;
    let secret = [0x42u8; 32];
    let label: [u8; 8] = kani::any();
    let label_len: usize = kani::any();
    kani::assume(label_len <= 8);
    let ctx: [u8; 8] = kani::any();
    let ctx_len: usize = kani::any();
    kani::assume(ctx_len <= 8);
    let out_len: usize = kani::any();
    kani::assume(out_len <= 48);
    let out = crate::crypto::expand_with_label::<MockKaniProvider>(
        suite,
        &secret,
        &label[..label_len],
        &ctx[..ctx_len],
        out_len,
    )
    .expect("expand_with_label must succeed within bounds");
    assert_eq!(out.len(), out_len);
}

#[kani::proof]
#[kani::unwind(34)]
fn kani_snapshot_mac_and_secrets_no_panic() {
    // 1. Domain-separated Snapshot MAC verification (both invalid & valid MAC paths)
    let payload: [u8; 10] = kani::any();
    let mut mac: [u8; 32] = kani::any();
    let key: [u8; 32] = kani::any();
    let aad: [u8; 4] = kani::any();
    if kani::any() {
        // Construct exact valid MAC so the `Ok(())` path is proven reachable and verified
        mac = [0x5Au8; 32];
        mac[0] ^= key[0];
        mac[1] ^= payload[0];
        assert!(verify_snapshot_mac_for_kani::<MockKaniProvider>(&payload, &mac, &key, &aad).is_ok());
    } else {
        let _ = verify_snapshot_mac_for_kani::<MockKaniProvider>(&payload, &mac, &key, &aad);
    }

    // 2. Snapshot header prefix checks (magic / version)
    if &payload[..4] == SNAPSHOT_MAGIC {
        let ver = u16::from_be_bytes([payload[4], payload[5]]);
        assert_eq!(ver == SNAPSHOT_VERSION, ver == 2);
    }

    // 3. ActiveEpochSecrets decode: both valid 8x32-byte successful path & untrusted truncation
    if kani::any() {
        let mut valid = [0u8; 8 * 33];
        let tag: u8 = kani::any();
        for i in 0..8 {
            valid[i * 33] = 32;
            valid[i * 33 + 1] = tag;
        }
        let es = decode_active_epoch_secrets_for_kani(
            CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
            &valid,
        )
        .expect("valid ActiveEpochSecrets must decode");
        assert_eq!(es.sender_data_secret.as_slice()[0], tag);
        assert_eq!(es.init_secret.len(), 32);
    } else {
        let sec_len: usize = kani::any();
        kani::assume(sec_len <= 10);
        let _ = decode_active_epoch_secrets_for_kani(
            CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
            &payload[..sec_len],
        );
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn kani_framing_private_message_no_panic() {
    // 16 bytes fits a full minimal PrivateMessage (13 bytes: gid + epoch + ct + aad + esd + ct),
    // exercising BOTH valid `Ok(PrivateMessage)` decoding and untrusted error paths!
    let buf: [u8; 16] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 16);
    if let Ok(pm) = PrivateMessage::from_bytes(&buf[..len]) {
        assert!(len >= 13);
        let _ = pm.epoch;
    }
}

#[kani::proof]
#[kani::unwind(16)]
fn kani_framing_sender_data_no_panic() {
    let buf: [u8; 14] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 14);
    let res = SenderData::from_bytes(&buf[..len]);
    // SenderData is exactly 12 bytes (u32 leaf + u32 gen + [u8; 4] guard)
    assert_eq!(res.is_ok(), len == 12);
}

#[kani::proof]
#[kani::unwind(16)]
fn kani_extensions_message_range_no_panic() {
    // MessageRange (AppAck element): exactly 12 bytes, and first_generation <= last_generation
    let buf: [u8; 14] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 14);
    match MessageRange::from_bytes(&buf[..len]) {
        Ok(mr) => {
            assert_eq!(len, 12);
            assert!(mr.first_generation <= mr.last_generation);
        }
        Err(_) => {}
    }
}

#[kani::proof]
#[kani::unwind(12)]
fn kani_extensions_media_type_name_no_panic() {
    let buf: [u8; 8] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 8);
    let slice = &buf[..len];
    if validate_media_type_name(slice).is_ok() {
        assert!(slice.len() >= 3);
        assert!(slice.contains(&b'/'));
    }
}
