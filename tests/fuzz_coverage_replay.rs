//! Deterministic fuzz seed corpus replay with explicit NON-ZERO coverage assertions for:
//! - encrypt count > 0
//! - decrypt OK count > 0
//! - out-of-order decrypt count > 0
//! - NonzeroPadding zero-burn rejection count > 0
//! - tamper / MAC rejection count > 0
//!
//! Runs across BOTH `RustCryptoProvider` and `LibcruxPqProvider`.

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Decode, Encode, Writer};
use rmls::crypto::{CryptoProvider, RustCryptoProvider};
#[cfg(feature = "libcrux-pq")]
use rmls::crypto::LibcruxPqProvider;
use rmls::framing::{
    FramedContentAuthData, FramedContentBody, MlsMessage, MlsMessageBody, PrivateMessage,
    SenderData, peek_wire_header,
};
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::proposals::Proposal;
use rmls::secret_tree::{SecretTree, apply_reuse_guard};
use rmls::snapshot::decode_snapshot;
use rmls::types::{
    Capabilities, CipherSuite, ContentType, Credential, Error, Lifetime, ProtocolVersion,
};

struct ReplayRng(u64);
impl TryRng for ReplayRng {
    type Error = core::convert::Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        Ok(self.try_next_u64()? as u32)
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        Ok(self.0)
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Self::Error> {
        for c in dest.chunks_mut(8) {
            let b = self.try_next_u64()?.to_le_bytes();
            c.copy_from_slice(&b[..c.len()]);
        }
        Ok(())
    }
}
impl TryCryptoRng for ReplayRng {}

#[derive(Default, Debug)]
struct CoverageCounters {
    encrypt_ok: usize,
    decrypt_ok: usize,
    out_of_order_ok: usize,
    nonzero_padding_no_burn: usize,
    tamper_rejected: usize,
}

fn replay_snapshot_coverage<P: CryptoProvider>() {
    let seed_dir = "fuzz/corpus/fuzz_snapshot_roundtrip";
    let mut seeds: Vec<Vec<u8>> = Vec::new();
    if let Ok(entries) = std::fs::read_dir(seed_dir) {
        for entry in entries.flatten() {
            if let Ok(bytes) = std::fs::read(entry.path()) {
                seeds.push(bytes);
            }
        }
    }
    assert!(
        !seeds.is_empty(),
        "seed corpus directory {seed_dir} must contain curated seeds"
    );

    let mut cov = CoverageCounters::default();
    let mac_key = [0x42u8; 32];

    let mut real_v2_restored = 0usize;

    for data in &seeds {
        let _ = peek_wire_header(data);
        if let Ok(restored) = Group::<P>::restore_verified(data, &mac_key, None, 0, 0) {
            let re = restored.snapshot(&mac_key).unwrap();
            assert_eq!(re.as_slice(), data.as_slice());
            real_v2_restored += 1;
            continue;
        }
        if data.len() < 4 {
            continue;
        }
        let suite = CipherSuite::ALL[(data[0] as usize) % 4];
        let seed = u64::from_le_bytes([
            data[0],
            data[1],
            data[2],
            data[3],
            data.get(4).copied().unwrap_or(1),
            data.get(5).copied().unwrap_or(2),
            data.get(6).copied().unwrap_or(3),
            data.get(7).copied().unwrap_or(4),
        ]);
        let mut rng = ReplayRng(seed);
        let mut a_seed = [0u8; 32];
        let mut b_seed = [0u8; 32];
        rng.fill_bytes(&mut a_seed);
        rng.fill_bytes(&mut b_seed);

        let caps = Capabilities::default_for_suite(suite);
        let lt = Lifetime {
            not_before: 1,
            not_after: 10_000_000,
        };
        let mut alice = Group::<P>::create(
            suite,
            b"cov-snap".to_vec(),
            Credential::Basic(b"a".to_vec()),
            &a_seed,
            caps.clone(),
            lt,
            vec![],
            vec![],
            GroupConfig::default(),
            &mut rng,
        )
        .unwrap();
        let (b_kp, b_sec) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"b".to_vec()),
            &b_seed,
            caps,
            lt,
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let st = alice
            .create_commit(
                vec![Proposal::Add(Box::new(b_kp.clone()))],
                false,
                vec![],
                false,
                Some(100),
                &|_| None,
                &mut rng,
            )
            .unwrap();
        let w = st.welcome.clone().unwrap();
        alice.merge_staged_commit(st).unwrap();
        let mut bob = Group::<P>::join_from_welcome(
            &w,
            &b_kp,
            &b_sec,
            None,
            GroupConfig::default(),
            &|_| None,
        )
        .unwrap();

        // NonzeroPadding no-burn test (using Alice's un-consumed SecretTree BEFORE she sends gen 0)
        if (data[1] & 1) != 0 {
            let a_snap = alice.snapshot(&mac_key).unwrap();
            let mut parsed = decode_snapshot::<P>(&a_snap, &mac_key, None, 0).unwrap();
            let (_, gk) = parsed
                .secret_tree
                .next_send_key::<P>(0, ContentType::Application)
                .unwrap();
            let rg = [9, 8, 7, 6];
            let nonce = apply_reuse_guard(gk.nonce.as_array(), &rg);
            let mut pt = Writer::new();
            FramedContentBody::Application(b"bad".to_vec())
                .encode_body(&mut pt)
                .unwrap();
            FramedContentAuthData {
                signature: vec![0xAA; suite.sig_len()],
                confirmation_tag: None,
            }
            .encode_for(ContentType::Application, &mut pt)
            .unwrap();
            pt.write_bytes(&[0, 1]);
            let mut aad = Writer::new();
            aad.write_opaque(alice.group_id()).unwrap();
            aad.write_u64(alice.epoch());
            ContentType::Application.encode(&mut aad).unwrap();
            aad.write_opaque(&[]).unwrap();
            let ct = P::aead_seal(
                suite,
                gk.key.as_slice(),
                nonce.as_slice(),
                aad.as_slice(),
                pt.as_slice(),
            )
            .unwrap();
            let sd_gk = SecretTree::sender_data_key_nonce::<P>(
                suite,
                parsed.epoch_secrets.sender_data_secret.as_slice(),
                &ct,
            )
            .unwrap();
            let mut sd_aad = Writer::new();
            sd_aad.write_opaque(alice.group_id()).unwrap();
            sd_aad.write_u64(alice.epoch());
            ContentType::Application.encode(&mut sd_aad).unwrap();
            let enc_sd = P::aead_seal(
                suite,
                sd_gk.key.as_slice(),
                sd_gk.nonce.as_slice(),
                sd_aad.as_slice(),
                &SenderData {
                    leaf_index: 0,
                    generation: 0,
                    reuse_guard: rg,
                }
                .to_bytes()
                .unwrap(),
            )
            .unwrap();
            let bad_wire = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::PrivateMessage(Box::new(PrivateMessage {
                    group_id: alice.group_id().to_vec(),
                    epoch: alice.epoch(),
                    content_type: ContentType::Application,
                    authenticated_data: vec![],
                    encrypted_sender_data: enc_sd,
                    ciphertext: ct,
                })),
            }
            .to_bytes()
            .unwrap();
            assert!(matches!(
                bob.process_message(&bad_wire, Some(100), &|_| None),
                Err(Error::NonzeroPadding)
            ));
            cov.nonzero_padding_no_burn += 1;
        }

        let m0 = alice
            .create_application_message(b"payload-0", vec![], &mut rng)
            .unwrap();
        let m1 = alice
            .create_application_message(b"payload-1", vec![], &mut rng)
            .unwrap();
        cov.encrypt_ok += 2;

        // Tamper rejection on ciphertext
        let mut tampered = m1.clone();
        let last = tampered.len() - 1;
        tampered[last] ^= 0xff;
        assert!(bob.process_message(&tampered, Some(100), &|_| None).is_err());
        cov.tamper_rejected += 1;

        // Out-of-order decrypt (m1 first, then snapshot/restore, then m0)
        let ProcessedMessage::Application { plaintext: p1, .. } =
            bob.process_message(&m1, Some(100), &|_| None).unwrap()
        else {
            panic!("expected app");
        };
        assert_eq!(p1, b"payload-1");
        cov.decrypt_ok += 1;

        let snap = bob.snapshot(&mac_key).unwrap();
        let mut bad_snap = snap.as_slice().to_vec();
        bad_snap[0] ^= 0xff;
        assert!(Group::<P>::restore(&bad_snap, &mac_key, None, 0, 0).is_err());
        cov.tamper_rejected += 1;

        let mut bob2 = Group::<P>::restore(&snap, &mac_key, Some(alice.group_id()), 0, 0).unwrap();
        let ProcessedMessage::Application { plaintext: p0, .. } =
            bob2.process_message(&m0, Some(100), &|_| None).unwrap()
        else {
            panic!("expected app");
        };
        assert_eq!(p0, b"payload-0");
        cov.decrypt_ok += 1;
        cov.out_of_order_ok += 1;
    }

    // Replay ALL 4 curated fuzz seed directories so no corpus directory is ever left untested!
    for dir in [
        "fuzz/corpus/fuzz_wire_roundtrip",
        "fuzz/corpus/fuzz_stateful_group",
        "fuzz/corpus/fuzz_differential_peers",
    ] {
        let mut count = 0usize;
        for entry in std::fs::read_dir(dir).expect(dir).flatten() {
            let bytes = std::fs::read(entry.path()).expect("read seed");
            let _ = peek_wire_header(&bytes);
            if let Ok(m) = MlsMessage::from_bytes(&bytes) {
                assert_eq!(m.to_bytes().unwrap(), bytes);
            }
            count += 1;
        }
        assert!(count > 0, "seed directory {dir} must be non-empty");
    }

    // Also verify HMAC-bypass snapshot parser fuzz path (Snapshot v2 domain-separated MAC)
    for data in &seeds {
        if !data.is_empty() && data.len() <= 65536 {
            let mac = P::hmac_sha256_chunks(&mac_key, &[data, &0u64.to_be_bytes()]).unwrap();
            let mut signed = Vec::with_capacity(data.len() + 32);
            signed.extend_from_slice(data);
            signed.extend_from_slice(&mac);
            let _ = Group::<P>::restore(&signed, &mac_key, None, 0, 0);
        }
    }

    // Explicit NON-ZERO coverage assertions for every critical path!
    assert!(
        real_v2_restored >= 2,
        "seed corpus must include real RMLS v2 snapshots (incl. 0x0001 and 0x0020)"
    );
    assert!(cov.encrypt_ok > 0, "encrypt coverage must be non-zero");
    assert!(cov.decrypt_ok > 0, "decrypt OK coverage must be non-zero");
    assert!(cov.out_of_order_ok > 0, "out-of-order coverage must be non-zero");
    assert!(
        cov.nonzero_padding_no_burn > 0,
        "NonzeroPadding zero-burn coverage must be non-zero"
    );
    assert!(
        cov.tamper_rejected > 0,
        "tamper rejection coverage must be non-zero"
    );
}

#[test]
fn fuzz_seed_coverage_rustcrypto() {
    replay_snapshot_coverage::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn fuzz_seed_coverage_libcrux_pq() {
    replay_snapshot_coverage::<LibcruxPqProvider>();
}

/// Helper to regenerate the curated real Snapshot v2 seed files (`0x0001` and `0x0020`)
/// in `fuzz/corpus/fuzz_snapshot_roundtrip/` with `mac_key = [0x42u8; 32]`.
#[test]
#[ignore]
fn generate_real_snapshot_v2_seeds() {
    let mac_key = [0x42u8; 32];
    for (name, suite) in [
        (
            "real_snap_v2_0001",
            CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
        ),
        (
            "real_snap_v2_0020",
            CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44,
        ),
    ] {
        let mut rng = ReplayRng(0x5EED_0000 ^ u64::from(suite.id()));
        let mut sa = [0u8; 32];
        let mut sb = [0u8; 32];
        rng.fill_bytes(&mut sa);
        rng.fill_bytes(&mut sb);
        let caps = Capabilities::default_for_suite(suite);
        let lt = Lifetime {
            not_before: 1,
            not_after: 10_000_000,
        };
        let mut alice = Group::<RustCryptoProvider>::create(
            suite,
            b"seed-v2".to_vec(),
            Credential::Basic(b"alice".to_vec()),
            &sa,
            caps.clone(),
            lt,
            vec![],
            vec![],
            GroupConfig::default(),
            &mut rng,
        )
        .unwrap();
        let (b_kp, b_sec) = Group::<RustCryptoProvider>::create_key_package(
            suite,
            Credential::Basic(b"bob".to_vec()),
            &sb,
            caps,
            lt,
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let st = alice
            .create_commit(
                vec![Proposal::Add(Box::new(b_kp.clone()))],
                false,
                vec![],
                false,
                Some(100),
                &|_| None,
                &mut rng,
            )
            .unwrap();
        let w = st.welcome.clone().unwrap();
        alice.merge_staged_commit(st).unwrap();
        let mut bob = Group::<RustCryptoProvider>::join_from_welcome(
            &w,
            &b_kp,
            &b_sec,
            None,
            GroupConfig::default(),
            &|_| None,
        )
        .unwrap();
        // Advance 1 epoch so past_epochs is populated, plus 1 out-of-order skipped slot!
        let st2 = alice
            .create_commit(vec![], false, vec![], false, Some(100), &|_| None, &mut rng)
            .unwrap();
        let cw2 = st2.commit_message.clone().unwrap();
        alice.merge_staged_commit(st2).unwrap();
        let ProcessedMessage::StagedCommit(bst2) =
            bob.process_message(&cw2, Some(100), &|_| None).unwrap()
        else {
            panic!("expected commit");
        };
        bob.merge_staged_commit(*bst2).unwrap();
        let _m0 = alice
            .create_application_message(b"m0", vec![], &mut rng)
            .unwrap();
        let m1 = alice
            .create_application_message(b"m1", vec![], &mut rng)
            .unwrap();
        let _ = bob.process_message(&m1, Some(100), &|_| None).unwrap();
        let snap = bob.snapshot(&mac_key).unwrap();
        let path = format!("fuzz/corpus/fuzz_snapshot_roundtrip/{name}");
        std::fs::write(&path, &snap).unwrap();
        println!("wrote {path} ({} bytes)", snap.len());
    }
}
