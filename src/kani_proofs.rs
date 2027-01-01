//! Kani Rust MIR bounded model-checking proofs for panic-freedom, arithmetic safety,
//! and core protocol invariants directly on `rmls` production code (verified with `cargo kani`).

use rand_core::CryptoRng;

use crate::codec::{Decode, MAX_VARINT, Reader, Writer, opaque_wire_len, varint_len};
use crate::crypto::CryptoProvider;
use crate::extensions::{
    MessageRange, reject_zero_or_component_grease, reject_zero_or_grease, validate_media_type_name,
};
use crate::framing::{PrivateMessage, SenderData, peek_wire_header};
use crate::secret_tree::{
    RatchetLimits, SecretTree, apply_reuse_guard, plan_forward_receive, validate_receive_sender,
    validate_secret_tree_params, validate_send_generation,
};
use crate::snapshot::{
    MAX_FORWARD_GAP_LIMIT, MAX_PAST_EPOCHS_LIMIT, MAX_SKIPPED_KEYS_LIMIT, SNAPSHOT_MAGIC,
    SNAPSHOT_VERSION, TLV_CRITICAL_BIT, decode_active_epoch_secrets_for_kani,
    parse_snapshot_header_for_kani, parse_snapshot_meta_for_kani,
    parse_snapshot_tlv_frame_for_kani, verify_snapshot_mac_for_kani,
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
        // Fold key AND every byte across ALL chunks (including payload, aad_len, and aad) so Kani
        // genuinely exercises AAD binding and rejects any single-byte tamper (F-23).
        let mut out = [0x5Au8; 32];
        for (i, &k) in key.iter().enumerate() {
            out[i & 31] ^= k;
        }
        let mut idx = 0usize;
        for chunk in chunks {
            for &b in *chunk {
                out[idx & 31] = out[idx & 31].wrapping_add(b).rotate_left(1);
                idx = idx.wrapping_add(1);
            }
            out[idx & 31] ^= 0xA5;
            idx = idx.wrapping_add(1);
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

/// Non-circular GREASE verification against BOTH the explicit RFC 9420 §13.5 15-value table
/// (`0xFAFA` is private use!) AND the draft-11 §7.5 8-value component GREASE table (F-09, F-23).
#[kani::proof]
fn kani_grease_and_suite_boundaries() {
    const RFC9420_GREASE_TABLE: [u16; 15] = [
        0x0A0A, 0x1A1A, 0x2A2A, 0x3A3A, 0x4A4A, 0x5A5A, 0x6A6A, 0x7A7A, 0x8A8A, 0x9A9A, 0xAAAA,
        0xBABA, 0xCACA, 0xDADA, 0xEAEA,
    ];
    const COMPONENT_GREASE_TABLE: [u16; 8] = [
        0x0A0A, 0x1A1A, 0x2A2A, 0x3A3A, 0x4A4A, 0x5A5A, 0x6A6A, 0x7A7A,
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
    let in_comp_table = COMPONENT_GREASE_TABLE.contains(&id);
    let rc = reject_zero_or_component_grease(id);
    if id == 0 {
        assert_eq!(rc, Err(Error::ZeroIdNotAllowed));
    } else if in_comp_table {
        assert_eq!(rc, Err(Error::GreaseNotAllowed(id)));
    } else {
        assert_eq!(rc, Ok(()));
    }
    let cs = CipherSuite::from_u16(id);
    let is_supported = matches!(id, 0x0001 | 0x0003 | 0x0010 | 0x0020);
    assert_eq!(cs.is_ok(), is_supported);
}

#[kani::proof]
#[kani::unwind(8)]
fn kani_tree_math_parent_sibling_and_lca() {
    // Prove parent/sibling symmetry, subtree containment, and exact LCA minimality (child
    // separation) on BOTH power-of-two AND non-power-of-two trees n ∈ 2..=8 (F-23)!
    let n: u32 = kani::any();
    kani::assume(n >= 2 && n <= 8);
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
    // Cover BOTH SHA-256 (0x0001) & SHA-384 (0x0020), stack fast path (<= 128B),
    // heap fallback (> 128B, multi-byte varint >= 64), and out_len overflow error (F-23).
    let suite = if kani::any() {
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519
    } else {
        CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44
    };
    let secret = [0x42u8; 48];
    let sec_slice = &secret[..suite.hash_len()];
    let label = b"secret";
    let mode: u8 = kani::any();
    kani::assume(mode <= 2);
    match mode {
        0 => {
            // Stack fast path (<= 128B)
            let ctx = [0x11u8; 8];
            let ctx_len: usize = kani::any();
            kani::assume(ctx_len <= 8);
            let out_len: usize = kani::any();
            kani::assume(out_len <= 48);
            let out = crate::crypto::expand_with_label::<MockKaniProvider>(
                suite,
                sec_slice,
                label,
                &ctx[..ctx_len],
                out_len,
            )
            .expect("stack expand_with_label must succeed");
            assert_eq!(out.len(), out_len);
        }
        1 => {
            // Heap fallback (> 128B) + 2-byte varint (>= 64B context)
            let ctx = [0x22u8; 130];
            let out = crate::crypto::expand_with_label::<MockKaniProvider>(
                suite, sec_slice, label, &ctx, 32,
            )
            .expect("heap expand_with_label must succeed");
            assert_eq!(out.len(), 32);
        }
        _ => {
            // Overflow > 255 * hash_len rejected cleanly without panic
            let over = 255 * suite.hash_len() + 1;
            let res = crate::crypto::expand_with_label::<MockKaniProvider>(
                suite, sec_slice, label, b"ctx", over,
            );
            assert_eq!(res.err(), Some(Error::LengthOverflow));
        }
    }
}

#[kani::proof]
#[kani::unwind(36)]
fn kani_snapshot_mac_and_secrets_no_panic() {
    // 1. Domain-separated Snapshot MAC verification: valid MAC succeeds AND AAD tamper fails (F-23)
    let payload: [u8; 6] = kani::any();
    let key: [u8; 32] = kani::any();
    let aad: [u8; 3] = kani::any();
    let aad_len = (aad.len() as u64).to_be_bytes();
    let valid_mac =
        MockKaniProvider::hmac_sha256_chunks(&key, &[&payload, &aad_len, &aad]).unwrap();
    assert!(verify_snapshot_mac_for_kani::<MockKaniProvider>(&payload, &valid_mac, &key, &aad).is_ok());
    // Flip 1 bit of AAD -> MAC verification MUST reject!
    let mut bad_aad = aad;
    bad_aad[0] ^= 1;
    assert_eq!(
        verify_snapshot_mac_for_kani::<MockKaniProvider>(&payload, &valid_mac, &key, &bad_aad),
        Err(Error::InvalidMac)
    );

    // 2. ActiveEpochSecrets decode: both valid 8x32-byte successful path & untrusted truncation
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
        kani::assume(sec_len <= 6);
        let _ = decode_active_epoch_secrets_for_kani(
            CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
            &payload[..sec_len],
        );
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn kani_secret_tree_sender_data_key_nonce_no_panic() {
    // Bounded MIR proof (F-23): `SecretTree::sender_data_key_nonce` never panics for ANY
    // ciphertext length (0..=56, covering short < Nh, exact == Nh, and long > Nh) across
    // BOTH SHA-256 (0x0001) & SHA-384 (0x0020)!
    let suite = if kani::any() {
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519
    } else {
        CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44
    };
    let sds = [0x44u8; 48];
    let tag: u8 = kani::any();
    let ct = [tag; 56];
    let ct_len: usize = kani::any();
    kani::assume(ct_len <= 56);
    let gk = SecretTree::sender_data_key_nonce::<MockKaniProvider>(
        suite,
        &sds[..suite.hash_len()],
        &ct[..ct_len],
    )
    .expect("sender_data_key_nonce must succeed for all ciphertext lengths");
    assert_eq!(gk.key.len(), suite.aead_key_len());
    assert_eq!(gk.nonce.as_slice().len(), 12);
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

#[kani::proof]
#[kani::unwind(8)]
fn kani_codec_opaque_and_vec_bounds_no_panic() {
    let buf: [u8; 8] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 8);
    let slice = &buf[..len];
    let mode: u8 = kani::any();
    kani::assume(mode <= 3);
    match mode {
        0 => {
            // Bounded opaque slice: never panics, enforces max_len and cursor bounds
            let max_len: usize = kani::any();
            let mut r = Reader::new(slice);
            if let Ok(s) = r.read_opaque_slice_bounded(max_len) {
                assert!(s.len() <= max_len);
                assert!(s.len() <= len);
                assert!(r.pos() <= len);
            }
        }
        1 => {
            // Option tag validation: tags >= 2 MUST return InvalidOptionTag
            let mut r = Reader::new(slice);
            let res = r.read_option(|sr| sr.read_u8());
            if len > 0 && buf[0] >= 2 {
                assert_eq!(res, Err(Error::InvalidOptionTag));
            }
        }
        2 => {
            // u16_vec & u32_vec decode bounds: never panic, enforce max_items & exact alignment
            let max_items: usize = kani::any();
            kani::assume(max_items <= 4);
            let mut r16 = Reader::new(slice);
            if let Ok(v) = r16.read_u16_vec(max_items) {
                let mut r16_len = Reader::new(slice);
                let byte_len = r16_len.read_varint().unwrap() as usize;
                assert_eq!(byte_len % 2, 0);
                assert_eq!(byte_len, v.len() * 2);
                assert_eq!(r16.pos(), r16_len.pos() + byte_len);
                assert!(v.len() <= max_items);
            }
            let mut r32 = Reader::new(slice);
            if let Ok(v) = r32.read_u32_vec(max_items) {
                let mut r32_len = Reader::new(slice);
                let byte_len = r32_len.read_varint().unwrap() as usize;
                assert_eq!(byte_len % 4, 0);
                assert_eq!(byte_len, v.len() * 4);
                assert_eq!(r32.pos(), r32_len.pos() + byte_len);
                assert!(v.len() <= max_items);
            }
        }
        _ => {
            // Bounded vector decode: never panics and enforces max_items
            let max_items: usize = kani::any();
            kani::assume(max_items <= 4);
            let mut r = Reader::new(slice);
            if let Ok(v) = r.read_vec_bounded(max_items, |sr| sr.read_u8()) {
                assert!(v.len() <= max_items);
                assert!(v.len() <= len);
            }
        }
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn kani_codec_varint_and_counting_writer_parity() {
    let v: u32 = kani::any();
    kani::assume(v <= MAX_VARINT);
    let mut w = Writer::new();
    let mut cw = Writer::counting();
    w.write_varint(v as usize).unwrap();
    cw.write_varint(v as usize).unwrap();
    assert_eq!(w.len(), varint_len(v as usize));
    assert_eq!(cw.len(), varint_len(v as usize));

    let n: usize = kani::any();
    kani::assume(n <= 16);
    let payload = [0xABu8; 16];
    let mut ow = Writer::new();
    ow.write_opaque(&payload[..n]).unwrap();
    assert_eq!(ow.len(), opaque_wire_len(n));
}

#[kani::proof]
fn kani_tree_math_leaf_and_subtree_range_all_u32_no_panic() {
    let x: u32 = kani::any();
    let n: u32 = kani::any();
    let _ = tree_math::leaf_to_node(x);
    let _ = tree_math::node_to_leaf(x);
    if let Ok((lo, hi)) = tree_math::subtree_leaf_range(x, n) {
        assert!(lo <= hi);
        assert!(hi < n);
        assert_eq!(tree_math::leaf_in_subtree(lo, x), Ok(true));
        assert_eq!(tree_math::leaf_in_subtree(hi, x), Ok(true));
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn kani_tree_math_direct_path_invariants() {
    // Covers power-of-two (1, 2, 4) and non-power-of-two (3) left-balanced trees
    let n: u32 = match kani::any::<u8>() & 3 {
        0 => 1,
        1 => 2,
        2 => 3,
        _ => 4,
    };
    let w = tree_math::node_width(n).unwrap();
    let x: u32 = kani::any();
    kani::assume(x < w);
    let r = tree_math::root(n).unwrap();

    let dp = tree_math::direct_path(x, n).unwrap();
    if x == r {
        assert!(dp.is_empty());
    } else {
        assert_eq!(dp.last().copied(), Some(r));
        assert!(dp[0] < w);
        assert_eq!(tree_math::parent(x, n), Ok(dp[0]));
    }
}

#[kani::proof]
fn kani_secret_tree_receive_bounds_and_own_ratchet_rejection() {
    // Full-u32 / full-usize proof over ALL possible sender_leaf, own_leaf, current_generation,
    // generation, and RatchetLimits values (no artificial small-gap bound needed!).
    let n_leaves: u32 = kani::any();
    let sender_leaf: u32 = kani::any();
    let own_leaf: Option<u32> = if kani::any() { Some(kani::any()) } else { None };
    let sender_res = validate_receive_sender(n_leaves, sender_leaf, own_leaf);
    if sender_leaf >= n_leaves {
        assert_eq!(sender_res, Err(Error::NodeOutOfBounds));
    } else if own_leaf == Some(sender_leaf) {
        assert_eq!(sender_res, Err(Error::OwnRatchetSkippedSlotForbidden));
    } else {
        assert_eq!(sender_res, Ok(()));
    }

    let current_gen: u32 = kani::any();
    let generation: u32 = kani::any();
    let is_handshake: bool = kani::any();
    let limits = RatchetLimits {
        max_forward_app: kani::any(),
        max_forward_handshake: kani::any(),
        max_skipped_keys: kani::any(),
    };
    let max_gap = if is_handshake {
        limits.max_forward_handshake
    } else {
        limits.max_forward_app
    };
    let plan_res = plan_forward_receive(current_gen, generation, is_handshake, limits);
    if generation < current_gen {
        assert_eq!(plan_res, Err(Error::GenerationAlreadyConsumed));
    } else if generation - current_gen > max_gap || generation == u32::MAX {
        assert_eq!(plan_res, Err(Error::GenerationOutOfRange));
    } else {
        let (next_gen, retain_from) = plan_res.expect("valid forward generation must succeed");
        assert_eq!(next_gen, generation + 1);
        assert!(retain_from <= generation);
        let expected_retained = u64::from(generation).min(limits.max_skipped_keys as u64);
        assert_eq!(u64::from(generation - retain_from), expected_retained);
    }
}

#[kani::proof]
fn kani_secret_tree_send_and_init_bounds_no_panic() {
    // Full-u32 / full-usize proof over SecretTree init & outbound send generation bounds
    let suite = if kani::any() {
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519
    } else {
        CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44
    };
    let n_leaves: u32 = kani::any();
    let sec_len: usize = kani::any();
    let init_res = validate_secret_tree_params(suite, n_leaves, sec_len);
    if n_leaves == 0 || n_leaves > tree_math::MAX_LEAVES {
        assert_eq!(init_res, Err(Error::InvalidTreeSize));
    } else if sec_len != suite.hash_len() {
        assert_eq!(init_res, Err(Error::InvalidKeyLength));
    } else {
        let (width, root) = init_res.expect("valid SecretTree params must succeed");
        assert_eq!(width, (2 * n_leaves - 1) as usize);
        assert!(root < width);
    }

    let own_leaf: u32 = kani::any();
    let generation: u32 = kani::any();
    let send_res = validate_send_generation(n_leaves, own_leaf, generation);
    if own_leaf >= n_leaves {
        assert_eq!(send_res, Err(Error::NodeOutOfBounds));
    } else if generation == u32::MAX {
        assert_eq!(send_res, Err(Error::GenerationOutOfRange));
    } else {
        assert_eq!(send_res, Ok(generation + 1));
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn kani_snapshot_header_and_meta_bounds_no_panic() {
    if kani::any() {
        // Untrusted snapshot header framing: magic, version, group_id, rollback floor
        let hdr_buf: [u8; 32] = kani::any();
        let hdr_len: usize = kani::any();
        kani::assume(hdr_len <= 32);
        let min_rev: u64 = kani::any();
        let exp_gid = [0x42u8; 2];
        let check_gid: bool = kani::any();
        let exp = if check_gid { Some(&exp_gid[..]) } else { None };
        if let Ok((_suite, gid, _epoch, rev, tlv_bytes)) =
            parse_snapshot_header_for_kani(&hdr_buf[..hdr_len], exp, min_rev)
        {
            assert!(&hdr_buf[..4] == SNAPSHOT_MAGIC);
            assert_eq!(u16::from_be_bytes([hdr_buf[4], hdr_buf[5]]), SNAPSHOT_VERSION);
            assert!(!gid.is_empty());
            assert!(rev >= min_rev);
            if check_gid {
                assert_eq!(gid, &exp_gid[..]);
            }
            assert!(tlv_bytes.len() <= hdr_len);
        }
    } else {
        // Untrusted TAG_META payload: flags mask & ratchet/past-epoch limit caps
        let meta_buf: [u8; 22] = kani::any();
        let meta_len: usize = kani::any();
        kani::assume(meta_len <= 22);
        if let Ok((leaf, susp, evict, nmp, limits, max_past)) =
            parse_snapshot_meta_for_kani(&meta_buf[..meta_len])
        {
            assert_eq!(meta_len, 21);
            assert_eq!(leaf, u32::from_be_bytes([meta_buf[0], meta_buf[1], meta_buf[2], meta_buf[3]]));
            assert_eq!(meta_buf[4] & !0x07, 0);
            assert_eq!(susp, (meta_buf[4] & 0x01) != 0);
            assert_eq!(evict, (meta_buf[4] & 0x02) != 0);
            assert_eq!(nmp, (meta_buf[4] & 0x04) != 0);
            assert!(limits.max_skipped_keys <= MAX_SKIPPED_KEYS_LIMIT);
            assert!(limits.max_forward_app <= MAX_FORWARD_GAP_LIMIT);
            assert!(limits.max_forward_handshake <= MAX_FORWARD_GAP_LIMIT);
            assert!(max_past <= MAX_PAST_EPOCHS_LIMIT);
        }
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn kani_snapshot_tlv_frame_bounds_no_panic() {
    let tlv_buf: [u8; 10] = kani::any();
    let tlv_len: usize = kani::any();
    kani::assume(tlv_len <= 10);
    if let Ok(entries) = parse_snapshot_tlv_frame_for_kani(&tlv_buf[..tlv_len]) {
        let mut seen_opt = false;
        let mut prev_crit: Option<u16> = None;
        let mut prev_opt: Option<u16> = None;
        for (tag, val) in entries {
            assert!(val.len() <= tlv_len);
            if (tag & TLV_CRITICAL_BIT) != 0 {
                assert!(!seen_opt);
                if let Some(p) = prev_crit {
                    assert!(tag > p);
                }
                prev_crit = Some(tag);
            } else {
                assert_ne!(tag, 0);
                seen_opt = true;
                if let Some(p) = prev_opt {
                    assert!(tag > p);
                }
                prev_opt = Some(tag);
            }
        }
    }
}


