//! Regression tests targeting surviving mutants from `cargo-mutants` campaigns across
//! `src/commit/`, `src/proposals.rs`, `src/group/incoming.rs`, `src/tree/`, `src/extensions.rs`,
//! and `src/secret_tree.rs`, plus constant-time secret handling and concurrency/TSan stress checks.

use std::sync::{Arc, Barrier};
use std::thread;

use rand_core::{CryptoRng, TryCryptoRng, TryRng};
use subtle::ConstantTimeEq as _;

use rmls::codec::{Decode, Encode, Writer};
use rmls::commit::{
    apply_commit_proposals, create_key_package, make_group_info, process_welcome,
    validate_incoming_proposal, validate_key_package, validate_tree_capabilities,
    validate_update_leaf,
};
use rmls::crypto::{CryptoProvider, RustCryptoProvider, ct_eq, ct_is_zero, sign_with_label};
use rmls::extensions::{
    AppDataUpdateOp, COMP_APP_ACK, COMP_APP_COMPONENTS, COMP_CONTENT_MEDIA_TYPES, COMP_SAFE_AAD,
    ComponentData, ExtensionSite, MessageRange, apply_app_data_updates,
    apply_app_data_updates_with_processor, check_leaf_capabilities, check_leaf_supports_context,
    decode_app_ack, decode_component_list, decode_dictionary, decode_safe_aad, empty_aad,
    encode_app_ack, encode_component_list, encode_dictionary, encode_media_type_list,
    encode_safe_aad, key_package_is_last_resort, reject_zero_or_grease, safe_aad_enabled,
    validate_extensions, validate_media_type_list, validate_message_aad,
};
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::hpke;
use rmls::proposals::{
    Commit, MAX_PENDING_PER_SENDER, PendingProposal, Proposal, ProposalOrRef, ProposalQueue,
    ReInitProposal, make_key_package_ref,
};
use rmls::secret_tree::{Ratchet, RatchetLimits, SecretTree, apply_reuse_guard};
use rmls::snapshot::{decode_snapshot, encode_snapshot};
use rmls::tree::{MAX_TREE_WIRE_BYTES, PrivateTreeKeys, RatchetTree};
use rmls::tree_math;
use rmls::types::{
    Capabilities, CipherSuite, ContentType, Credential, Error, Extension, GroupSecrets, LeafNode,
    LeafNodeSource, Lifetime, MAX_CAPABILITIES, MAX_EXTENSIONS, MAX_PROPOSALS_PER_COMMIT, Node,
    PreSharedKeyId, ProtocolVersion, Psk, RequiredCapabilities, ResumptionPskUsage, SecretArray,
    SecretBytes, Sender, UpdatePath, UpdatePathNode, Welcome, WireFormat,
};

struct DetRng(u64);
impl TryRng for DetRng {
    type Error = core::convert::Infallible;
    fn try_next_u32(&mut self) -> core::result::Result<u32, Self::Error> {
        Ok(self.try_next_u64()? as u32)
    }
    fn try_next_u64(&mut self) -> core::result::Result<u64, Self::Error> {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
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
impl TryCryptoRng for DetRng {}

const SUITE_25519: CipherSuite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;
const SUITE_PQ: CipherSuite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;

fn default_lt() -> Lifetime {
    Lifetime {
        not_before: 100,
        not_after: 10_000,
    }
}

fn full_caps(suite: CipherSuite) -> Capabilities {
    Capabilities {
        versions: vec![ProtocolVersion::Mls10 as u16],
        cipher_suites: vec![suite.id()],
        extensions: vec![Extension::APP_DATA_DICTIONARY, 0x000a, 0x00f1],
        proposals: vec![8, 9, 10],
        credentials: vec![Credential::BASIC_TYPE],
    }
}

fn rand_seed(rng: &mut impl CryptoRng) -> [u8; 32] {
    let mut s = [0u8; 32];
    rng.fill_bytes(&mut s);
    s
}

fn make_pair<P: CryptoProvider>(
    suite: CipherSuite,
    rng: &mut impl CryptoRng,
) -> (Group<P>, Group<P>) {
    let a_seed = rand_seed(rng);
    let b_seed = rand_seed(rng);
    let mut alice = Group::<P>::create(
        suite,
        b"mut-group".to_vec(),
        Credential::Basic(b"alice".to_vec()),
        &a_seed,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        GroupConfig::default(),
        rng,
    )
    .unwrap();
    let (bob_kp, bob_sec) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &b_seed,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        rng,
    )
    .unwrap();
    let staged = alice
        .create_commit(
            vec![Proposal::Add(Box::new(bob_kp.clone()))],
            false,
            vec![],
            false,
            Some(500),
            &|_| None,
            rng,
        )
        .unwrap();
    let welcome = staged.welcome.clone().unwrap();
    alice.merge_staged_commit(staged).unwrap();
    let bob = Group::<P>::join_from_welcome(
        &welcome,
        &bob_kp,
        &bob_sec,
        None,
        GroupConfig::default(),
        &|_| None,
    )
    .unwrap();
    (alice, bob)
}

fn make_four_members<P: CryptoProvider>(
    suite: CipherSuite,
    rng: &mut impl CryptoRng,
) -> (Group<P>, Group<P>, Group<P>, Group<P>) {
    let a_seed = rand_seed(rng);
    let b_seed = rand_seed(rng);
    let c_seed = rand_seed(rng);
    let d_seed = rand_seed(rng);
    let mut alice = Group::<P>::create(
        suite,
        b"mut-4m".to_vec(),
        Credential::Basic(b"alice".to_vec()),
        &a_seed,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        GroupConfig::default(),
        rng,
    )
    .unwrap();
    let (b_kp, b_sec) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &b_seed,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        rng,
    )
    .unwrap();
    let (c_kp, c_sec) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"carol".to_vec()),
        &c_seed,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        rng,
    )
    .unwrap();
    let (d_kp, d_sec) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"dave".to_vec()),
        &d_seed,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        rng,
    )
    .unwrap();
    let staged = alice
        .create_commit(
            vec![
                Proposal::Add(Box::new(b_kp.clone())),
                Proposal::Add(Box::new(c_kp.clone())),
                Proposal::Add(Box::new(d_kp.clone())),
            ],
            false,
            vec![],
            false,
            Some(500),
            &|_| None,
            rng,
        )
        .unwrap();
    let welcome = staged.welcome.clone().unwrap();
    alice.merge_staged_commit(staged).unwrap();
    let bob = Group::<P>::join_from_welcome(&welcome, &b_kp, &b_sec, None, GroupConfig::default(), &|_| None).unwrap();
    let carol = Group::<P>::join_from_welcome(&welcome, &c_kp, &c_sec, None, GroupConfig::default(), &|_| None).unwrap();
    let dave = Group::<P>::join_from_welcome(&welcome, &d_kp, &d_sec, None, GroupConfig::default(), &|_| None).unwrap();
    // Run one UpdatePath commit by Alice so interior ParentNodes (nodes 1 and 3) are populated
    let mut bob = bob;
    let mut carol = carol;
    let mut dave = dave;
    let path_staged = alice
        .create_commit(vec![], false, vec![], false, Some(500), &|_| None, rng)
        .unwrap();
    let path_wire = path_staged.commit_message.clone().unwrap();
    alice.merge_staged_commit(path_staged).unwrap();
    for m in [&mut bob, &mut carol, &mut dave] {
        let ProcessedMessage::StagedCommit(sc) = m.process_message(&path_wire, Some(500), &|_| None).unwrap() else {
            panic!("expected commit");
        };
        m.merge_staged_commit(*sc).unwrap();
    }
    (alice, bob, carol, dave)
}

// ============================================================================
// 1. Constant-time helpers, SecretBytes/SecretArray, evicted snapshots & TSan
// ============================================================================

#[test]
fn constant_time_helpers_and_evicted_snapshot_zero_checks() {
    assert!(ct_is_zero(&[]));
    assert!(ct_is_zero(&[0u8; 32]));
    for pos in 0..32 {
        let mut buf = [0u8; 32];
        buf[pos] = 0x01;
        assert!(!ct_is_zero(&buf));
    }

    let sb1 = SecretBytes::from_slice(b"secret-value-1");
    let sb2 = SecretBytes::from_slice(b"secret-value-1");
    let sb3 = SecretBytes::from_slice(b"secret-value-2");
    let sb4 = SecretBytes::from_slice(b"short");
    assert!(bool::from(sb1.ct_eq(&sb2)));
    assert!(!bool::from(sb1.ct_eq(&sb3)));
    assert!(!bool::from(sb1.ct_eq(&sb4)));
    assert!(format!("{sb1:?}").contains("REDACTED"));

    let sa1 = SecretArray::new([0x5Au8; 16]);
    let sa2 = SecretArray::new([0x5Au8; 16]);
    let sa3 = SecretArray::new([0x5Bu8; 16]);
    assert!(bool::from(sa1.ct_eq(&sa2)));
    assert!(!bool::from(sa1.ct_eq(&sa3)));
    assert!(format!("{sa1:?}").contains("REDACTED"));

    // Verify evicted snapshot rejects non-zero sig_seed AND each non-zero ActiveEpochSecrets slot
    let mut rng = DetRng(101);
    let (mut alice, mut bob) = make_pair::<RustCryptoProvider>(SUITE_25519, &mut rng);
    let staged = alice
        .create_commit(vec![Proposal::Remove(1)], false, vec![], false, None, &|_| None, &mut rng)
        .unwrap();
    let commit_wire = staged.commit_message.clone().unwrap();
    alice.merge_staged_commit(staged).unwrap();
    let ProcessedMessage::StagedCommit(bob_staged) =
        bob.process_message(&commit_wire, None, &|_| None).unwrap()
    else {
        panic!("expected StagedCommit");
    };
    assert!(bob_staged.self_removed());
    bob.merge_staged_commit(*bob_staged).unwrap();
    assert!(bob.is_evicted());

    let mac_key = [0x33u8; 32];
    let snap = bob.snapshot(&mac_key).unwrap();
    let base_data = decode_snapshot::<RustCryptoProvider>(snap.as_slice(), &mac_key, None, 0).unwrap();

    // Non-zero sig_seed in evicted snapshot -> InvalidSnapshot
    let mut bad = base_data.clone();
    bad.sig_seed = SecretArray::new([0x01u8; 32]);
    let bad_snap = encode_snapshot::<RustCryptoProvider>(&bad, &mac_key).unwrap();
    assert_eq!(
        decode_snapshot::<RustCryptoProvider>(bad_snap.as_slice(), &mac_key, None, 0).err(),
        Some(Error::InvalidSnapshot)
    );

    // Non-zero in EACH of the 8 ActiveEpochSecrets fields in evicted snapshot -> InvalidSnapshot
    for slot in 0..8 {
        let mut d = base_data.clone();
        let nz = SecretBytes::from_slice(&[0x01u8; 32]);
        match slot {
            0 => d.epoch_secrets.sender_data_secret = nz,
            1 => d.epoch_secrets.exporter_secret = nz,
            2 => d.epoch_secrets.epoch_authenticator = nz,
            3 => d.epoch_secrets.external_secret = nz,
            4 => d.epoch_secrets.confirmation_key = nz,
            5 => d.epoch_secrets.membership_key = nz,
            6 => d.epoch_secrets.resumption_psk = nz,
            _ => d.epoch_secrets.init_secret = nz,
        }
        let s = encode_snapshot::<RustCryptoProvider>(&d, &mac_key).unwrap();
        assert_eq!(
            decode_snapshot::<RustCryptoProvider>(s.as_slice(), &mac_key, None, 0).err(),
            Some(Error::InvalidSnapshot),
            "evicted secret slot {slot} must fail constant-time zero check"
        );
    }
}

#[test]
fn concurrent_group_shared_cached_sig_key_and_reads_tsan() {
    // Compile-time Send + Sync assertions for Group across providers
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<Group<RustCryptoProvider>>();
    #[cfg(feature = "libcrux-pq")]
    assert_send_sync::<Group<rmls::LibcruxPqProvider>>();

    // Stress-test concurrent lazy initialization of Arc<OnceLock<ExpandedSigKey>> + concurrent reads
    // across both Ed25519 (0x0001) and ML-DSA-44 (0x0020) groups under ThreadSanitizer!
    // Use `bob` (joined via Welcome, never signed yet) so `cached_sig_key` starts uninitialized.
    for suite in [SUITE_25519, SUITE_PQ] {
        let mut rng = DetRng(0xCAFE_BABE ^ u64::from(suite.id()));
        let (_alice, bob) = make_pair::<RustCryptoProvider>(suite, &mut rng);
        let shared = Arc::new(bob);
        let threads = 6usize;
        let barrier = Arc::new(Barrier::new(threads));
        let mut handles = Vec::with_capacity(threads);

        for tid in 0..threads {
            let g_arc = Arc::clone(&shared);
            let mut g_clone = (*shared).clone(); // Shares the SAME Arc<OnceLock<ExpandedSigKey>>!
            let b = Arc::clone(&barrier);
            handles.push(thread::spawn(move || {
                let mut trng = DetRng(0x1000 + tid as u64);
                let mac_key = [tid as u8; 32];
                b.wait();
                // Race signing (initializes cached_sig_key OnceLock) + read-only snapshots/exports
                let wire = g_clone
                    .create_application_message(b"concurrent-msg", vec![], &mut trng)
                    .unwrap();
                assert!(!wire.is_empty());
                let snap = g_arc.snapshot(&mac_key).unwrap();
                assert!(!snap.is_empty());
                let exp = g_arc.export_secret(b"tsan-test", b"ctx", 32).unwrap();
                assert_eq!(exp.len(), 32);
                let gi = g_arc.export_group_info(true, true, &mut trng).unwrap();
                assert!(!gi.is_empty());
                let th = g_arc.tree().tree_hash::<RustCryptoProvider>(suite).unwrap();
                assert_eq!(th.as_slice(), g_arc.tree_hash());
            }));
        }
        for h in handles {
            h.join().expect("worker thread must not panic");
        }
    }
}

// ============================================================================
// 2. SecretTree mutation regressions (src/secret_tree.rs)
// ============================================================================

#[test]
fn secret_tree_mutation_regressions() {
    // apply_reuse_guard exact XOR truth table on every byte 0..4 (kills |= and &= mutants!)
    let nonce = [0xFFu8, 0xFF, 0xFF, 0xFF, 1, 2, 3, 4, 5, 6, 7, 8];
    let guard = [0xFFu8, 0xFF, 0xFF, 0xFF];
    let masked = apply_reuse_guard(&nonce, &guard);
    assert_eq!(
        masked.as_array(),
        &[0x00, 0x00, 0x00, 0x00, 1, 2, 3, 4, 5, 6, 7, 8]
    );
    let masked2 = apply_reuse_guard(&[0x00; 12], &[0x0F, 0xF0, 0x33, 0xCC]);
    assert_eq!(&masked2.as_array()[..4], &[0x0F, 0xF0, 0x33, 0xCC]);

    // SecretTree::new n_leaves boundaries: 0 -> err, MAX_LEAVES -> ok, MAX_LEAVES + 1 -> err
    assert_eq!(
        SecretTree::new(
            SUITE_25519,
            SecretBytes::zeroed(32),
            0,
            RatchetLimits::default(),
        )
        .err(),
        Some(Error::InvalidTreeSize)
    );
    assert!(
        SecretTree::new(
            SUITE_25519,
            SecretBytes::zeroed(32),
            tree_math::MAX_LEAVES,
            RatchetLimits::default(),
        )
        .is_ok()
    );
    assert_eq!(
        SecretTree::new(
            SUITE_25519,
            SecretBytes::zeroed(32),
            tree_math::MAX_LEAVES + 1,
            RatchetLimits::default(),
        )
        .err(),
        Some(Error::InvalidTreeSize)
    );

    // ensure_leaf_ratchets rejects half-initialized leaf (handshake Some, application None)
    let mut half = SecretTree::new(
        SUITE_25519,
        SecretBytes::zeroed(32),
        2,
        RatchetLimits::default(),
    )
    .unwrap();
    half.handshake[0] = Some(Ratchet {
        generation: 0,
        secret: SecretBytes::zeroed(32),
        skipped: vec![],
    });
    assert_eq!(
        half.ensure_leaf_ratchets::<RustCryptoProvider>(0),
        Err(Error::InvalidSnapshot)
    );

    // commit_send_key rejects plan with bad new_generation != expected_generation + 1
    let mut send_st = SecretTree::new(
        SUITE_25519,
        SecretBytes::zeroed(32),
        2,
        RatchetLimits::default(),
    )
    .unwrap();
    let (_, _, mut bad_plan) = send_st
        .peek_send_key::<RustCryptoProvider>(0, ContentType::Application)
        .unwrap();
    bad_plan.new_generation = 5;
    assert_eq!(
        send_st.commit_send_key::<RustCryptoProvider>(bad_plan),
        Err(Error::GenerationAlreadyConsumed)
    );

    // plan_forward_receive exact boundary (gap == max_gap OK, gap == max_gap + 1 Err)
    let limits = RatchetLimits {
        max_forward_app: 3,
        max_forward_handshake: 2,
        max_skipped_keys: 2,
    };
    let mut st = SecretTree::new(SUITE_25519, SecretBytes::zeroed(32), 2, limits).unwrap();
    // gap == 4 > 3 -> GenerationOutOfRange
    assert_eq!(
        st.peek_receive_key::<RustCryptoProvider>(1, Some(0), ContentType::Application, 4)
            .err(),
        Some(Error::GenerationOutOfRange)
    );
    // gap == 3 == max_forward_app -> OK, retains ONLY tail 2 skipped keys (gens 1 & 2, NOT gen 0)
    let (_, plan3) = st
        .peek_receive_key::<RustCryptoProvider>(1, Some(0), ContentType::Application, 3)
        .unwrap();
    assert_eq!(plan3.newly_skipped.len(), 2);
    assert_eq!(plan3.newly_skipped[0].0, 1);
    assert_eq!(plan3.newly_skipped[1].0, 2);
    st.commit_receive_key::<RustCryptoProvider>(plan3).unwrap();
    assert_eq!(st.application[1].as_ref().unwrap().skipped.len(), 2);

    // Stale skipped plan (out-of-bounds idx OR wrong generation) -> GenerationAlreadyConsumed
    let (_, mut skip_plan) = st
        .peek_receive_key::<RustCryptoProvider>(1, Some(0), ContentType::Application, 1)
        .unwrap();
    let mut oob_plan = skip_plan.clone();
    oob_plan.from_skipped_index = Some(2); // == len (kills < -> <=)
    assert_eq!(
        st.commit_receive_key::<RustCryptoProvider>(oob_plan),
        Err(Error::GenerationAlreadyConsumed)
    );
    skip_plan.generation = 99; // wrong gen at valid idx (kills && -> ||)
    assert_eq!(
        st.commit_receive_key::<RustCryptoProvider>(skip_plan),
        Err(Error::GenerationAlreadyConsumed)
    );

    // Second forward jump pushes skipped.len() to 5 with max_skipped_keys = 3 (5 - 3 = 2 != 5 / 3 = 1)
    let limits3 = RatchetLimits {
        max_forward_app: 10,
        max_forward_handshake: 2,
        max_skipped_keys: 3,
    };
    let mut st3 = SecretTree::new(SUITE_25519, SecretBytes::zeroed(32), 2, limits3).unwrap();
    let (_, p3) = st3
        .peek_receive_key::<RustCryptoProvider>(1, Some(0), ContentType::Application, 3)
        .unwrap();
    st3.commit_receive_key::<RustCryptoProvider>(p3).unwrap();
    assert_eq!(st3.application[1].as_ref().unwrap().skipped.len(), 3);
    let (_, p6) = st3
        .peek_receive_key::<RustCryptoProvider>(1, Some(0), ContentType::Application, 6)
        .unwrap();
    st3.commit_receive_key::<RustCryptoProvider>(p6).unwrap();
    let skipped = &st3.application[1].as_ref().unwrap().skipped;
    assert_eq!(skipped.len(), 3);
    assert_eq!(skipped[0].0, 2);
    assert_eq!(skipped[1].0, 4);
    assert_eq!(skipped[2].0, 5);

    // max_skipped_keys == 0 retains ZERO skipped keys
    let zero_skip_limits = RatchetLimits {
        max_forward_app: 5,
        max_forward_handshake: 5,
        max_skipped_keys: 0,
    };
    let st0 = SecretTree::new(SUITE_25519, SecretBytes::zeroed(32), 2, zero_skip_limits).unwrap();
    let (_, p2) = st0
        .peek_receive_key::<RustCryptoProvider>(1, Some(0), ContentType::Application, 2)
        .unwrap();
    assert!(p2.newly_skipped.is_empty());

    // Huge max_skipped_keys (> u32::MAX on 64-bit, low 32 bits == 0) must NOT truncate to 0
    #[cfg(target_pointer_width = "64")]
    {
        let huge_skip_limits = RatchetLimits {
            max_forward_app: 5,
            max_forward_handshake: 5,
            max_skipped_keys: 1usize << 32,
        };
        let st_huge =
            SecretTree::new(SUITE_25519, SecretBytes::zeroed(32), 2, huge_skip_limits).unwrap();
        let (_, p_huge) = st_huge
            .peek_receive_key::<RustCryptoProvider>(1, Some(0), ContentType::Application, 3)
            .unwrap();
        assert_eq!(p_huge.newly_skipped.len(), 3);
    }
}

// ============================================================================
// 3. Extensions & draft-11 components mutation regressions (src/extensions.rs)
// ============================================================================

#[test]
fn extensions_mutation_regressions() {
    // MessageRange equal (first == last) succeeds; inverted (first > last) fails on BOTH encode & decode
    let eq_mr = MessageRange {
        sender: 0,
        first_generation: 5,
        last_generation: 5,
    };
    let ack_bytes = encode_app_ack(&[eq_mr]).unwrap();
    assert_eq!(decode_app_ack(&ack_bytes).unwrap(), vec![eq_mr]);

    let inv_mr = MessageRange {
        sender: 0,
        first_generation: 6,
        last_generation: 5,
    };
    assert_eq!(encode_app_ack(&[inv_mr]), Err(Error::InvalidAppAck));
    let mut raw_inv = Writer::new();
    raw_inv.write_u32(0);
    raw_inv.write_u32(7);
    raw_inv.write_u32(5);
    assert_eq!(MessageRange::from_bytes(raw_inv.as_slice()), Err(Error::InvalidAppAck));

    // reject_zero_or_grease
    assert_eq!(reject_zero_or_grease(0), Err(Error::ZeroIdNotAllowed));
    assert_eq!(reject_zero_or_grease(0x0A0A), Err(Error::GreaseNotAllowed(0x0A0A)));
    assert_eq!(reject_zero_or_grease(0x0006), Ok(()));

    // decode_component_list allow_grease true vs false
    let comp_with_grease = encode_component_list(&[1, 0x0A0A]).unwrap();
    assert_eq!(
        decode_component_list(&comp_with_grease, false),
        Err(Error::GreaseNotAllowed(0x0A0A))
    );
    assert_eq!(decode_component_list(&comp_with_grease, true), Ok(vec![1, 0x0A0A]));

    // validate_media_type_name / validate_media_type_list edge cases
    let ok_mt = encode_media_type_list(&[(b"text/plain", &[(b"charset", b"utf-8")])]).unwrap();
    assert!(validate_media_type_list(&ok_mt).is_ok());

    for bad_name in [
        b"textplain".as_slice(),
        b"/plain",
        b"text/",
        b"text/plain/extra",
        b"te xt/plain",
        b"text/pl ain",
    ] {
        let mut w = Writer::new();
        w.write_sub(|lw| {
            lw.write_opaque(bad_name)?;
            lw.write_opaque(&[])?;
            Ok(())
        })
        .unwrap();
        assert_eq!(
            validate_media_type_list(w.as_slice()),
            Err(Error::InvalidMediaType),
            "bad media type {:?} must fail",
            core::str::from_utf8(bad_name)
        );
    }

    // Bad parameter name (empty & non-tchar)
    for bad_pname in [b"".as_slice(), b"bad name"] {
        let mut w = Writer::new();
        w.write_sub(|lw| {
            lw.write_opaque(b"text/plain")?;
            lw.write_sub(|pw| {
                pw.write_opaque(bad_pname)?;
                pw.write_opaque(b"val")
            })
        })
        .unwrap();
        assert_eq!(validate_media_type_list(w.as_slice()), Err(Error::InvalidMediaType));
    }

    // MAX_CAPABILITIES exact boundary for media types (256 OK, 257 Err) and params (256 OK, 257 Err)
    let make_mt_count = |n: usize| -> Vec<u8> {
        let mut w = Writer::new();
        w.write_sub(|lw| {
            for _ in 0..n {
                lw.write_opaque(b"a/b")?;
                lw.write_opaque(&[])?;
            }
            Ok(())
        })
        .unwrap();
        w.into_bytes()
    };
    assert!(validate_media_type_list(&make_mt_count(MAX_CAPABILITIES)).is_ok());
    assert_eq!(
        validate_media_type_list(&make_mt_count(MAX_CAPABILITIES + 1)),
        Err(Error::LimitExceeded)
    );
    let make_param_count = |n: usize| -> Vec<u8> {
        let mut w = Writer::new();
        w.write_sub(|lw| {
            lw.write_opaque(b"a/b")?;
            lw.write_sub(|pw| {
                for _ in 0..n {
                    pw.write_opaque(b"k")?;
                    pw.write_opaque(b"v")?;
                }
                Ok(())
            })
        })
        .unwrap();
        w.into_bytes()
    };
    assert!(validate_media_type_list(&make_param_count(MAX_CAPABILITIES)).is_ok());
    assert_eq!(
        validate_media_type_list(&make_param_count(MAX_CAPABILITIES + 1)),
        Err(Error::LimitExceeded)
    );

    // validate_extensions: MAX_EXTENSIONS boundary (256 OK, 257 Err) & site restrictions
    let mut exts_256: Vec<Extension> = (0..MAX_EXTENSIONS)
        .map(|i| Extension {
            extension_type: 0x8000 + i as u16,
            extension_data: vec![],
        })
        .collect();
    assert!(validate_extensions(&exts_256, ExtensionSite::GroupContext).is_ok());
    exts_256.push(Extension {
        extension_type: 0x8000 + MAX_EXTENSIONS as u16,
        extension_data: vec![],
    });
    assert_eq!(
        validate_extensions(&exts_256, ExtensionSite::GroupContext),
        Err(Error::LimitExceeded)
    );

    let valid_req_cap = RequiredCapabilities {
        extension_types: vec![0x0006],
        proposal_types: vec![8],
        credential_types: vec![Credential::BASIC_TYPE],
    }
    .to_bytes()
    .unwrap();
    let req_ext = Extension {
        extension_type: Extension::REQUIRED_CAPABILITIES,
        extension_data: valid_req_cap,
    };
    assert!(validate_extensions(core::slice::from_ref(&req_ext), ExtensionSite::GroupContext).is_ok());
    assert_eq!(
        validate_extensions(core::slice::from_ref(&req_ext), ExtensionSite::LeafNode),
        Err(Error::InvalidExtension)
    );
    let grease_req = Extension {
        extension_type: Extension::REQUIRED_CAPABILITIES,
        extension_data: RequiredCapabilities {
            extension_types: vec![0x0A0A],
            proposal_types: vec![],
            credential_types: vec![],
        }
        .to_bytes()
        .unwrap(),
    };
    assert_eq!(
        validate_extensions(&[grease_req], ExtensionSite::GroupContext),
        Err(Error::GreaseNotAllowed(0x0A0A))
    );

    // RATCHET_TREE / EXTERNAL_PUB only in GroupInfo; EXTERNAL_SENDERS only in GroupContext; APPLICATION_ID only in LeafNode
    for ty in [Extension::RATCHET_TREE, Extension::EXTERNAL_PUB] {
        let e = Extension {
            extension_type: ty,
            extension_data: vec![1, 2],
        };
        assert!(validate_extensions(core::slice::from_ref(&e), ExtensionSite::GroupInfo).is_ok());
        assert_eq!(
            validate_extensions(core::slice::from_ref(&e), ExtensionSite::GroupContext),
            Err(Error::InvalidExtension)
        );
    }
    let ext_senders_ok = Extension {
        extension_type: Extension::EXTERNAL_SENDERS,
        extension_data: vec![0], // empty vec<ExternalSender>
    };
    assert!(validate_extensions(core::slice::from_ref(&ext_senders_ok), ExtensionSite::GroupContext).is_ok());
    assert_eq!(
        validate_extensions(core::slice::from_ref(&ext_senders_ok), ExtensionSite::LeafNode),
        Err(Error::InvalidExtension)
    );
    let ext_senders_bad = Extension {
        extension_type: Extension::EXTERNAL_SENDERS,
        extension_data: vec![0x01, 0x05], // truncated opaque
    };
    assert_eq!(
        validate_extensions(&[ext_senders_bad], ExtensionSite::GroupContext),
        Err(Error::UnexpectedEof)
    );
    let app_id = Extension {
        extension_type: Extension::APPLICATION_ID,
        extension_data: b"app-1".to_vec(),
    };
    assert!(validate_extensions(core::slice::from_ref(&app_id), ExtensionSite::LeafNode).is_ok());
    assert_eq!(
        validate_extensions(core::slice::from_ref(&app_id), ExtensionSite::GroupContext),
        Err(Error::InvalidExtension)
    );

    // key_package_is_last_resort: normal KP -> Ok(false)
    let mut rng = DetRng(202);
    let seed = rand_seed(&mut rng);
    let (normal_kp, _) = create_key_package::<RustCryptoProvider>(
        SUITE_25519,
        Credential::Basic(b"u".to_vec()),
        &seed,
        full_caps(SUITE_25519),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    assert_eq!(key_package_is_last_resort(&normal_kp), Ok(false));

    // SafeAAD helpers: enabled/disabled, empty_aad, encode/decode ordering, validate_message_aad
    assert_eq!(safe_aad_enabled(&[]), Ok(false));
    assert_eq!(empty_aad(&[]), Ok(Vec::new()));
    let safe_aad_dict = encode_dictionary(&[ComponentData {
        component_id: COMP_SAFE_AAD,
        data: encode_component_list(&[0x0040]).unwrap(),
    }])
    .unwrap();
    let gc_with_safe_aad = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: safe_aad_dict,
    }];
    assert_eq!(safe_aad_enabled(&gc_with_safe_aad), Ok(true));
    assert_eq!(empty_aad(&gc_with_safe_aad), Ok(vec![0x00]));
    let good_aad = encode_safe_aad(&[
        ComponentData {
            component_id: 10,
            data: b"a".to_vec(),
        },
        ComponentData {
            component_id: 20,
            data: b"b".to_vec(),
        },
    ])
    .unwrap();
    assert_eq!(decode_safe_aad(&good_aad).unwrap().len(), 2);
    assert!(validate_message_aad(&gc_with_safe_aad, &good_aad).is_ok());
    assert_eq!(
        validate_message_aad(&gc_with_safe_aad, b"not-safe-aad"),
        Err(Error::InvalidSafeAad)
    );
    // Duplicate & descending component IDs rejected by BOTH encode_safe_aad & decode_safe_aad
    let dup_items = [
        ComponentData { component_id: 10, data: vec![] },
        ComponentData { component_id: 10, data: vec![] },
    ];
    assert_eq!(encode_safe_aad(&dup_items), Err(Error::InvalidSafeAad));
    let desc_items = [
        ComponentData { component_id: 20, data: vec![] },
        ComponentData { component_id: 10, data: vec![] },
    ];
    assert_eq!(encode_safe_aad(&desc_items), Err(Error::InvalidSafeAad));
    let mut raw_dup = Writer::new();
    raw_dup.write_vec(&dup_items).unwrap();
    assert_eq!(decode_safe_aad(raw_dup.as_slice()), Err(Error::InvalidSafeAad));
    let mut raw_desc = Writer::new();
    raw_desc.write_vec(&desc_items).unwrap();
    assert_eq!(decode_safe_aad(raw_desc.as_slice()), Err(Error::InvalidSafeAad));

    // check_leaf_capabilities: missing version / suite / credential / non-default leaf ext
    let base_leaf = normal_kp.leaf_node.clone();
    assert!(check_leaf_capabilities(SUITE_25519, &base_leaf).is_ok());

    let mut no_ver = base_leaf.clone();
    no_ver.capabilities.versions.clear();
    assert_eq!(check_leaf_capabilities(SUITE_25519, &no_ver), Err(Error::InvalidLeafNode));

    let mut no_suite = base_leaf.clone();
    no_suite.capabilities.cipher_suites.clear();
    assert_eq!(check_leaf_capabilities(SUITE_25519, &no_suite), Err(Error::InvalidLeafNode));

    let mut no_cred = base_leaf.clone();
    no_cred.capabilities.credentials.clear();
    assert_eq!(check_leaf_capabilities(SUITE_25519, &no_cred), Err(Error::InvalidLeafNode));

    let mut default_ext5_leaf = base_leaf.clone();
    default_ext5_leaf.extensions.push(Extension {
        extension_type: 5,
        extension_data: vec![],
    });
    assert!(check_leaf_capabilities(SUITE_25519, &default_ext5_leaf).is_ok());

    let mut unlisted_ext6_leaf = base_leaf.clone();
    unlisted_ext6_leaf.capabilities.extensions.clear();
    unlisted_ext6_leaf.extensions.push(Extension {
        extension_type: 6,
        extension_data: vec![],
    });
    assert_eq!(
        check_leaf_capabilities(SUITE_25519, &unlisted_ext6_leaf),
        Err(Error::UnsupportedExtension(6))
    );

    // check_leaf_supports_context: GroupContext ext 5 vs 6, RequiredCapabilities (ext/prop/cred),
    // and draft-11 app_components + safe_aad requirements
    let gc_ext5 = vec![Extension {
        extension_type: 5,
        extension_data: vec![0],
    }];
    let mut bare_leaf = base_leaf.clone();
    bare_leaf.capabilities.extensions.clear();
    bare_leaf.capabilities.proposals.clear();
    assert!(check_leaf_supports_context(&gc_ext5, &bare_leaf).is_ok());

    let req_cap_ext = |exts: Vec<u16>, props: Vec<u16>, creds: Vec<u16>| {
        vec![Extension {
            extension_type: Extension::REQUIRED_CAPABILITIES,
            extension_data: RequiredCapabilities {
                extension_types: exts,
                proposal_types: props,
                credential_types: creds,
            }
            .to_bytes()
            .unwrap(),
        }]
    };
    // Default ext 5 & prop 7 do NOT need listing; non-default ext 6 & prop 8 DO!
    assert!(check_leaf_supports_context(&req_cap_ext(vec![5], vec![7], vec![1]), &bare_leaf).is_ok());
    assert_eq!(
        check_leaf_supports_context(&req_cap_ext(vec![6], vec![], vec![]), &bare_leaf),
        Err(Error::UnsupportedExtension(6))
    );
    assert!(check_leaf_supports_context(&req_cap_ext(vec![6], vec![], vec![]), &base_leaf).is_ok());
    assert_eq!(
        check_leaf_supports_context(&req_cap_ext(vec![], vec![8], vec![]), &bare_leaf),
        Err(Error::UnsupportedProposalType(8))
    );
    assert!(check_leaf_supports_context(&req_cap_ext(vec![], vec![8], vec![]), &base_leaf).is_ok());
    assert_eq!(
        check_leaf_supports_context(&req_cap_ext(vec![], vec![], vec![2]), &base_leaf),
        Err(Error::UnsupportedCredentialType(2))
    );

    // Draft-11 RequiredComponent checks: gc_safe_aad requiring component 0x0040 + app_components
    let mut leaf_with_safe_aad = base_leaf.clone();
    leaf_with_safe_aad.extensions.push(Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[ComponentData {
            component_id: COMP_SAFE_AAD,
            data: encode_component_list(&[0x0040]).unwrap(),
        }])
        .unwrap(),
    });
    assert!(check_leaf_supports_context(&gc_with_safe_aad, &leaf_with_safe_aad).is_ok());
    // Missing component 0x0040 in leaf's safe_aad -> MissingRequiredComponent(0x0040)
    let mut leaf_missing_sa_comp = base_leaf.clone();
    leaf_missing_sa_comp.extensions.push(Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[ComponentData {
            component_id: COMP_SAFE_AAD,
            data: encode_component_list(&[]).unwrap(),
        }])
        .unwrap(),
    });
    assert_eq!(
        check_leaf_supports_context(&gc_with_safe_aad, &leaf_missing_sa_comp),
        Err(Error::MissingRequiredComponent(0x0040))
    );
    // GroupContext requiring only COMP_APP_COMPONENTS itself + COMP_SAFE_AAD with [COMP_APP_COMPONENTS, COMP_SAFE_AAD]
    let gc_only_app_comp_1 = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[COMP_APP_COMPONENTS]).unwrap(),
        }])
        .unwrap(),
    }];
    assert!(check_leaf_supports_context(&gc_only_app_comp_1, &base_leaf).is_ok());
    let gc_req_comp3 = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[COMP_CONTENT_MEDIA_TYPES]).unwrap(),
        }])
        .unwrap(),
    }];
    assert_eq!(
        check_leaf_supports_context(&gc_req_comp3, &base_leaf),
        Err(Error::MissingRequiredComponent(COMP_CONTENT_MEDIA_TYPES))
    );
    let gc_safe_aad_self_ids = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[ComponentData {
            component_id: COMP_SAFE_AAD,
            data: encode_component_list(&[COMP_APP_COMPONENTS, COMP_SAFE_AAD]).unwrap(),
        }])
        .unwrap(),
    }];
    assert!(check_leaf_supports_context(&gc_safe_aad_self_ids, &leaf_missing_sa_comp).is_ok());

    // apply_app_data_updates & apply_app_data_updates_with_processor
    let comp1 = encode_component_list(&[0x0040, 0x0041]).unwrap();
    let updated_exts = apply_app_data_updates(
        &[],
        &[
            (COMP_APP_COMPONENTS, AppDataUpdateOp::Update(comp1)),
            (0x0040, AppDataUpdateOp::Update(b"v1".to_vec())),
            (0x0041, AppDataUpdateOp::Update(b"keep".to_vec())),
        ],
    )
    .unwrap();
    let dict_after = decode_dictionary(
        &updated_exts[0].extension_data,
        ExtensionSite::GroupContext,
    )
    .unwrap();
    assert_eq!(dict_after.len(), 3);

    // Conflict: Remove + Update on same component
    assert_eq!(
        apply_app_data_updates(
            &updated_exts,
            &[
                (0x0040, AppDataUpdateOp::Remove),
                (0x0040, AppDataUpdateOp::Update(b"v2".to_vec())),
            ],
        ),
        Err(Error::ConflictingProposals)
    );

    // Custom processor MUST NOT be invoked for built-in component <= 5 (e.g., COMP_APP_ACK=5),
    // MUST be invoked for > 5 (e.g. 0x0040), and Remove must remove ONLY the target entry.
    let custom_calls = std::cell::Cell::new(0usize);
    let proc_fn = |cid: u16, _cur: Option<&[u8]>, ops: &[&AppDataUpdateOp]| -> rmls::Result<Option<Vec<u8>>> {
        assert!(cid > COMP_APP_ACK, "processor must not be called for built-in <= 5");
        custom_calls.set(custom_calls.get() + 1);
        match ops[0] {
            AppDataUpdateOp::Remove => Ok(None),
            AppDataUpdateOp::Update(d) => {
                let mut out = b"custom:".to_vec();
                out.extend_from_slice(d);
                Ok(Some(out))
            }
        }
    };
    // Built-in component 5 (COMP_APP_ACK) in GroupContext is rejected by standard validator, NOT passed to proc_fn
    assert_eq!(
        apply_app_data_updates_with_processor(
            &updated_exts,
            &[(COMP_APP_ACK, AppDataUpdateOp::Update(vec![0]))],
            Some(&proc_fn),
        ),
        Err(Error::InvalidExtension)
    );
    assert_eq!(custom_calls.get(), 0);
    // Custom processor transforming Update on 0x0040 proves processor output is actually applied
    let after_custom_upd = apply_app_data_updates_with_processor(
        &updated_exts,
        &[(0x0040, AppDataUpdateOp::Update(b"v2".to_vec()))],
        Some(&proc_fn),
    )
    .unwrap();
    assert_eq!(custom_calls.get(), 1);
    let d_upd = decode_dictionary(&after_custom_upd[0].extension_data, ExtensionSite::GroupContext).unwrap();
    assert_eq!(
        d_upd.iter().find(|c| c.component_id == 0x0040).map(|c| c.data.as_slice()),
        Some(b"custom:v2".as_slice())
    );
    // Custom processor removing 0x0040 leaves 0x0041 intact
    let after_custom_rm = apply_app_data_updates_with_processor(
        &after_custom_upd,
        &[(0x0040, AppDataUpdateOp::Remove)],
        Some(&proc_fn),
    )
    .unwrap();
    assert_eq!(custom_calls.get(), 2);
    let d_rm = decode_dictionary(&after_custom_rm[0].extension_data, ExtensionSite::GroupContext).unwrap();
    assert!(d_rm.iter().all(|c| c.component_id != 0x0040));
    assert!(d_rm.iter().any(|c| c.component_id == 0x0041));

    // Standard removal of 0x0041 leaves COMP_APP_COMPONENTS intact
    let after_std_rm = apply_app_data_updates(
        &after_custom_rm,
        &[(0x0041, AppDataUpdateOp::Remove)],
    )
    .unwrap();
    let d_std = decode_dictionary(&after_std_rm[0].extension_data, ExtensionSite::GroupContext).unwrap();
    assert_eq!(d_std.len(), 1);
    assert_eq!(d_std[0].component_id, COMP_APP_COMPONENTS);
}

// ============================================================================
// 4. Proposals & ProposalQueue mutation regressions (src/proposals.rs)
// ============================================================================

#[test]
fn proposals_and_queue_mutation_regressions() {
    // Proposal::validate_syntax GCE arm rejects GREASE/duplicate extension
    let bad_gce = Proposal::GroupContextExtensions(vec![Extension {
        extension_type: 0x0A0A,
        extension_data: vec![],
    }]);
    assert_eq!(bad_gce.validate_syntax(), Err(Error::GreaseNotAllowed(0x0A0A)));

    // Proposal::decode AppDataUpdateOp::Remove (op byte 2) roundtrip
    let rm_prop = Proposal::AppDataUpdate {
        component_id: 0x0042,
        op: AppDataUpdateOp::Remove,
    };
    let encoded = rm_prop.to_bytes().unwrap();
    assert_eq!(Proposal::from_bytes(&encoded), Ok(rm_prop.clone()));

    // Debug redaction on Proposal variants
    assert!(format!("{rm_prop:?}").contains("AppDataUpdate"));
    assert!(format!("{:?}", Proposal::SelfRemove).contains("SelfRemove"));
    assert!(format!("{:?}", Proposal::ExternalInit(vec![0xAA; 16])).contains("REDACTED"));

    // Commit::encode MAX_PROPOSALS_PER_COMMIT boundary (4097 OK, 4098 Err)
    let ok_commit = Commit {
        proposals: vec![ProposalOrRef::Reference(vec![1]); MAX_PROPOSALS_PER_COMMIT],
        path: None,
    };
    assert!(ok_commit.to_bytes().is_ok());
    let too_many_commit = Commit {
        proposals: vec![ProposalOrRef::Reference(vec![1]); MAX_PROPOSALS_PER_COMMIT + 1],
        path: None,
    };
    assert_eq!(too_many_commit.to_bytes(), Err(Error::LimitExceeded));

    // ProposalQueue: record_own_self_remove, drop_by_ref, clear_pending, reset_for_new_epoch,
    // check_can_record_update_key (64 ok, overwrite existing at 64 ok, 65 err), other_pending_self_remove_refs
    let mut q = ProposalQueue::new();
    let sr_ref = vec![0x11u8; 32];
    assert!(q.record_own_self_remove(sr_ref.clone(), 0).is_ok());
    assert_eq!(
        q.record_own_self_remove(vec![0x22u8; 32], 0),
        Err(Error::DuplicateSelfRemoveInEpoch)
    );
    assert!(q.resolve(&sr_ref).is_some());

    // drop_by_ref returns false for absent ref, true for present ref
    assert!(!q.drop_by_ref(&[0x99u8; 32]));
    assert!(q.drop_by_ref(&sr_ref));
    // Retained own_self_remove still resolves after drop!
    assert!(q.resolve(&sr_ref).is_some());

    // other_pending_self_remove_refs returns ONLY peer SelfRemove refs (not own, not peer Remove)
    let peer_sr_ref = vec![0x33u8; 32];
    let peer_rm_ref = vec![0x44u8; 32];
    q.add(PendingProposal {
        reference: sr_ref.clone(),
        sender: Sender::Member(0),
        proposal: Proposal::SelfRemove,
    })
    .unwrap();
    q.add(PendingProposal {
        reference: peer_sr_ref.clone(),
        sender: Sender::Member(1),
        proposal: Proposal::SelfRemove,
    })
    .unwrap();
    q.add(PendingProposal {
        reference: peer_rm_ref.clone(),
        sender: Sender::Member(1),
        proposal: Proposal::Remove(2),
    })
    .unwrap();
    assert_eq!(q.other_pending_self_remove_refs(0), vec![peer_sr_ref.clone()]);

    // Update key capacity boundary: 64 distinct OK, overwrite existing at 64 OK, 65th Err
    for i in 0..MAX_PENDING_PER_SENDER {
        let mut r = vec![0u8; 32];
        r[0] = i as u8;
        q.record_own_update_key(r, SecretArray::new([i as u8; 32])).unwrap();
    }
    // Overwriting existing key 0 at capacity must succeed
    q.record_own_update_key(vec![0u8; 32], SecretArray::new([0xFE; 32])).unwrap();
    // 65th distinct key must fail with LimitExceeded
    let mut r65 = vec![0u8; 32];
    r65[0] = 200;
    assert_eq!(
        q.record_own_update_key(r65, SecretArray::new([0xFF; 32])),
        Err(Error::LimitExceeded)
    );

    // clear_pending empties pending but retains own_self_remove & pending_update_keys
    q.clear_pending();
    assert!(q.is_empty());
    assert!(q.own_self_remove.is_some());
    assert_eq!(q.pending_update_keys.len(), MAX_PENDING_PER_SENDER);

    // reset_for_new_epoch clears everything
    q.reset_for_new_epoch();
    assert!(q.is_empty());
    assert!(q.own_self_remove.is_none());
    assert!(q.pending_update_keys.is_empty());
}

// ============================================================================
// 5. Commit & Welcome mutation regressions (src/commit/mod.rs & welcome.rs)
// ============================================================================

#[test]
fn commit_and_welcome_mutation_regressions() {
    let mut rng = DetRng(303);
    let (alice, bob, carol, _dave) = make_four_members::<RustCryptoProvider>(SUITE_25519, &mut rng);

    // Multi-recipient Welcome already succeeded for bob (idx 0), carol (idx 1), dave (idx 2)!
    // Also explicitly verify process_welcome when our KP is at index 1 & when absent
    assert_eq!(bob.own_leaf(), 1);
    assert_eq!(carol.own_leaf(), 2);

    // validate_incoming_proposal: External ReInit with same group_id -> ReInitError
    let same_gid_reinit = Proposal::ReInit(ReInitProposal {
        group_id: alice.group_id().to_vec(),
        version: ProtocolVersion::Mls10,
        cipher_suite: SUITE_25519,
        extensions: vec![],
    });
    assert_eq!(
        validate_incoming_proposal::<RustCryptoProvider>(
            SUITE_25519,
            alice.group_context(),
            alice.tree(),
            Sender::External(0),
            WireFormat::PublicMessage,
            &same_gid_reinit,
            None,
            false,
        ),
        Err(Error::ReInitError)
    );

    // validate_app_data_update_intake: Remove of present component OK, Remove of absent component Err
    let mut gc_with_dict = alice.group_context().clone();
    gc_with_dict.extensions = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[
            ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[0x0040]).unwrap(),
            },
            ComponentData {
                component_id: 0x0040,
                data: b"x".to_vec(),
            },
        ])
        .unwrap(),
    }];
    assert!(
        validate_incoming_proposal::<RustCryptoProvider>(
            SUITE_25519,
            &gc_with_dict,
            alice.tree(),
            Sender::Member(0),
            WireFormat::PublicMessage,
            &Proposal::AppDataUpdate {
                component_id: 0x0040,
                op: AppDataUpdateOp::Remove,
            },
            None,
            false,
        )
        .is_ok()
    );
    assert_eq!(
        validate_incoming_proposal::<RustCryptoProvider>(
            SUITE_25519,
            &gc_with_dict,
            alice.tree(),
            Sender::Member(0),
            WireFormat::PublicMessage,
            &Proposal::AppDataUpdate {
                component_id: 0x0041,
                op: AppDataUpdateOp::Remove,
            },
            None,
            false,
        ),
        Err(Error::InvalidProposal)
    );

    // validate_update_leaf & validate_update_leaf_keys_against_tree:
    // Create a valid Update LeafNode for leaf 1, then tamper with source, signature, and duplicate keys!
    let bob_seed = rand_seed(&mut rng);
    let (_, fresh_pk) = hpke::derive_key_pair::<RustCryptoProvider>(SUITE_25519, &[0x77; 32]).unwrap();
    let make_signed_update = |enc_key: Vec<u8>, sig_seed: &[u8; 32], leaf_idx: u32, rng: &mut DetRng| -> LeafNode {
        let mut ln = LeafNode {
            encryption_key: enc_key,
            signature_key: RustCryptoProvider::sig_public_key(SUITE_25519, sig_seed),
            credential: Credential::Basic(b"bob-upd".to_vec()),
            capabilities: full_caps(SUITE_25519),
            leaf_node_source: LeafNodeSource::Update,
            extensions: vec![],
            signature: vec![],
        };
        let tbs = ln.encode_tbs(Some(alice.group_id()), Some(leaf_idx)).unwrap();
        ln.signature = sign_with_label::<RustCryptoProvider>(SUITE_25519, sig_seed, b"LeafNodeTBS", &tbs, rng).unwrap();
        ln
    };
    let good_upd = make_signed_update(fresh_pk.clone(), &bob_seed, 1, &mut rng);
    assert!(validate_update_leaf::<RustCryptoProvider>(SUITE_25519, alice.group_context(), 1, &good_upd).is_ok());

    // Wrong source -> InvalidLeafNode
    let mut bad_src = good_upd.clone();
    bad_src.leaf_node_source = LeafNodeSource::Commit(vec![]);
    assert_eq!(
        validate_update_leaf::<RustCryptoProvider>(SUITE_25519, alice.group_context(), 1, &bad_src),
        Err(Error::InvalidLeafNode)
    );
    // Bad signature -> InvalidSignature
    let mut bad_sig = good_upd.clone();
    bad_sig.signature[0] ^= 1;
    assert_eq!(
        validate_update_leaf::<RustCryptoProvider>(SUITE_25519, alice.group_context(), 1, &bad_sig),
        Err(Error::InvalidSignature)
    );

    // Update reusing peer leaf 0's encryption key -> DuplicateKeyInTree
    let dup_peer_ek = make_signed_update(
        alice.tree().leaf(0).unwrap().encryption_key.clone(),
        &bob_seed,
        1,
        &mut rng,
    );
    assert_eq!(
        validate_incoming_proposal::<RustCryptoProvider>(
            SUITE_25519,
            alice.group_context(),
            alice.tree(),
            Sender::Member(1),
            WireFormat::PublicMessage,
            &Proposal::Update(Box::new(dup_peer_ek)),
            None,
            false,
        ),
        Err(Error::DuplicateKeyInTree)
    );

    // Update reusing a parent node's encryption key -> DuplicateKeyInTree
    let parent_ek = alice.tree().parent_node(3).unwrap().encryption_key.clone();
    let dup_parent_ek = make_signed_update(parent_ek, &bob_seed, 1, &mut rng);
    assert_eq!(
        validate_incoming_proposal::<RustCryptoProvider>(
            SUITE_25519,
            alice.group_context(),
            alice.tree(),
            Sender::Member(1),
            WireFormat::PublicMessage,
            &Proposal::Update(Box::new(dup_parent_ek)),
            None,
            false,
        ),
        Err(Error::DuplicateKeyInTree)
    );

    // Update reusing peer leaf 0's signature key (with fresh encryption key): check validate_incoming_proposal rejects
    // Craft a tree where we know leaf 0's sig_seed to sign a valid Update for leaf 1 with leaf 0's sig_key!
    let shared_seed = rand_seed(&mut rng);
    let mut g_sig = Group::<RustCryptoProvider>::create(
        SUITE_25519,
        b"sig-dup".to_vec(),
        Credential::Basic(b"a".to_vec()),
        &shared_seed,
        full_caps(SUITE_25519),
        default_lt(),
        vec![],
        vec![],
        GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let other_seed = rand_seed(&mut rng);
    let (other_kp, _) = create_key_package::<RustCryptoProvider>(
        SUITE_25519,
        Credential::Basic(b"b".to_vec()),
        &other_seed,
        full_caps(SUITE_25519),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let st_add = g_sig
        .create_commit(vec![Proposal::Add(Box::new(other_kp))], false, vec![], false, Some(500), &|_| None, &mut rng)
        .unwrap();
    g_sig.merge_staged_commit(st_add).unwrap();
    let mut dup_sk_upd = LeafNode {
        encryption_key: fresh_pk.clone(),
        signature_key: RustCryptoProvider::sig_public_key(SUITE_25519, &shared_seed),
        credential: Credential::Basic(b"b".to_vec()),
        capabilities: full_caps(SUITE_25519),
        leaf_node_source: LeafNodeSource::Update,
        extensions: vec![],
        signature: vec![],
    };
    let tbs = dup_sk_upd.encode_tbs(Some(g_sig.group_id()), Some(1)).unwrap();
    dup_sk_upd.signature =
        sign_with_label::<RustCryptoProvider>(SUITE_25519, &shared_seed, b"LeafNodeTBS", &tbs, &mut rng).unwrap();
    assert_eq!(
        validate_incoming_proposal::<RustCryptoProvider>(
            SUITE_25519,
            g_sig.group_context(),
            g_sig.tree(),
            Sender::Member(1),
            WireFormat::PublicMessage,
            &Proposal::Update(Box::new(dup_sk_upd)),
            None,
            false,
        ),
        Err(Error::DuplicateKeyInTree)
    );

    // validate_tree_capabilities: mutual credential support check (leaf 0 Basic only, leaf 1 X509)
    let mut x509_caps = full_caps(SUITE_25519);
    x509_caps.credentials.push(Credential::X509_TYPE);
    let x_seed = rand_seed(&mut rng);
    let (x_kp, _) = create_key_package::<RustCryptoProvider>(
        SUITE_25519,
        Credential::X509(vec![b"cert".to_vec()]),
        &x_seed,
        x509_caps,
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let mut asym_tree = alice.tree().clone();
    asym_tree.add_leaf(x_kp.leaf_node).unwrap();
    assert_eq!(
        validate_tree_capabilities::<RustCryptoProvider>(SUITE_25519, &[], &asym_tree),
        Err(Error::UnsupportedCredentialType(Credential::X509_TYPE))
    );

    // apply_commit_proposals conflict rules:
    let mut q = ProposalQueue::new();
    let ref_u0 = vec![0x01; 32];
    let ref_u1a = vec![0x02; 32];
    let ref_u1b = vec![0x03; 32];
    let ref_sr1 = vec![0x04; 32];
    let ref_reinit = vec![0x05; 32];
    q.add(PendingProposal {
        reference: ref_u0.clone(),
        sender: Sender::Member(0),
        proposal: Proposal::Update(Box::new(good_upd.clone())),
    })
    .unwrap();
    q.add(PendingProposal {
        reference: ref_u1a.clone(),
        sender: Sender::Member(1),
        proposal: Proposal::Update(Box::new(good_upd.clone())),
    })
    .unwrap();
    q.add(PendingProposal {
        reference: ref_u1b.clone(),
        sender: Sender::Member(1),
        proposal: Proposal::Update(Box::new(good_upd.clone())),
    })
    .unwrap();
    q.add(PendingProposal {
        reference: ref_sr1.clone(),
        sender: Sender::Member(1),
        proposal: Proposal::SelfRemove,
    })
    .unwrap();
    let ok_reinit = Proposal::ReInit(ReInitProposal {
        group_id: b"new-gid".to_vec(),
        version: ProtocolVersion::Mls10,
        cipher_suite: SUITE_25519,
        extensions: vec![],
    });
    q.add(PendingProposal {
        reference: ref_reinit.clone(),
        sender: Sender::Member(1),
        proposal: ok_reinit.clone(),
    })
    .unwrap();

    let run_apply = |committer: Sender, items: &[ProposalOrRef]| {
        apply_commit_proposals::<RustCryptoProvider>(
            SUITE_25519,
            alice.group_context(),
            alice.tree(),
            &q,
            committer,
            Some(0),
            items,
            None,
            None,
        )
    };
    // ReInit combined with another proposal -> ConflictingProposals
    assert_eq!(
        run_apply(
            Sender::Member(0),
            &[
                ProposalOrRef::Proposal(Box::new(ok_reinit.clone())),
                ProposalOrRef::Proposal(Box::new(Proposal::Remove(2))),
            ],
        )
        .err(),
        Some(Error::ConflictingProposals)
    );
    // ExternalInit in member commit -> ExternalCommitError
    assert_eq!(
        run_apply(
            Sender::Member(0),
            &[ProposalOrRef::Proposal(Box::new(Proposal::ExternalInit(vec![1; 32])))],
        )
        .err(),
        Some(Error::ExternalCommitError)
    );
    // Duplicate ExternalInit in external commit -> ExternalCommitError
    assert_eq!(
        run_apply(
            Sender::NewMemberCommit,
            &[
                ProposalOrRef::Proposal(Box::new(Proposal::ExternalInit(vec![1; 32]))),
                ProposalOrRef::Proposal(Box::new(Proposal::ExternalInit(vec![2; 32]))),
            ],
        )
        .err(),
        Some(Error::ExternalCommitError)
    );
    // Duplicate GCE -> ConflictingProposals
    assert_eq!(
        run_apply(
            Sender::Member(0),
            &[
                ProposalOrRef::Proposal(Box::new(Proposal::GroupContextExtensions(vec![]))),
                ProposalOrRef::Proposal(Box::new(Proposal::GroupContextExtensions(vec![]))),
            ],
        )
        .err(),
        Some(Error::ConflictingProposals)
    );
    // Committer's own Update -> ConflictingProposals
    assert_eq!(
        run_apply(Sender::Member(0), &[ProposalOrRef::Reference(ref_u0)]).err(),
        Some(Error::ConflictingProposals)
    );
    // Two Updates for same leaf 1 -> ConflictingProposals
    assert_eq!(
        run_apply(
            Sender::Member(0),
            &[ProposalOrRef::Reference(ref_u1a.clone()), ProposalOrRef::Reference(ref_u1b)],
        )
        .err(),
        Some(Error::ConflictingProposals)
    );
    // SelfRemove(1) + Remove(1) -> ConflictingProposals
    assert_eq!(
        run_apply(
            Sender::Member(0),
            &[
                ProposalOrRef::Reference(ref_sr1.clone()),
                ProposalOrRef::Proposal(Box::new(Proposal::Remove(1))),
            ],
        )
        .err(),
        Some(Error::ConflictingProposals)
    );
    // SelfRemove(1) + Update(1) -> ConflictingProposals
    assert_eq!(
        run_apply(
            Sender::Member(0),
            &[
                ProposalOrRef::Reference(ref_sr1),
                ProposalOrRef::Reference(ref_u1a.clone()),
            ],
        )
        .err(),
        Some(Error::ConflictingProposals)
    );
    // Remove(1) + Update(1) -> ConflictingProposals
    assert_eq!(
        run_apply(
            Sender::Member(0),
            &[
                ProposalOrRef::Proposal(Box::new(Proposal::Remove(1))),
                ProposalOrRef::Reference(ref_u1a),
            ],
        )
        .err(),
        Some(Error::ConflictingProposals)
    );

    // create_key_package & validate_key_package: unlisted ext 6 rejected, GREASE KP ext allowed
    let kp_seed = rand_seed(&mut rng);
    let mut caps_no_ext = Capabilities::default_for_suite(SUITE_25519);
    let ext6 = Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: vec![0],
    };
    assert_eq!(
        create_key_package::<RustCryptoProvider>(
            SUITE_25519,
            Credential::Basic(b"k".to_vec()),
            &kp_seed,
            caps_no_ext.clone(),
            default_lt(),
            vec![],
            vec![ext6.clone()],
            &mut rng,
        )
        .err(),
        Some(Error::UnsupportedExtension(Extension::APP_DATA_DICTIONARY))
    );
    // GREASE KP ext allowed even without listing in capabilities
    let grease_kp_ext = Extension {
        extension_type: 0x0A0A,
        extension_data: vec![1, 2],
    };
    let (mut kp_ok, kp_sec) = create_key_package::<RustCryptoProvider>(
        SUITE_25519,
        Credential::Basic(b"k".to_vec()),
        &kp_seed,
        caps_no_ext.clone(),
        default_lt(),
        vec![],
        vec![grease_kp_ext],
        &mut rng,
    )
    .unwrap();
    assert!(validate_key_package::<RustCryptoProvider>(SUITE_25519, &kp_ok, &[], Some(500)).is_ok());
    // Wrong suite -> CipherSuiteMismatch
    assert_eq!(
        validate_key_package::<RustCryptoProvider>(SUITE_PQ, &kp_ok, &[], Some(500)),
        Err(Error::CipherSuiteMismatch)
    );
    // Unlisted non-default KP ext 6 on validate_key_package -> UnsupportedExtension(6)
    kp_ok.extensions.push(ext6);
    assert_eq!(
        validate_key_package::<RustCryptoProvider>(SUITE_25519, &kp_ok, &[], Some(500)),
        Err(Error::UnsupportedExtension(Extension::APP_DATA_DICTIONARY))
    );
    kp_ok.extensions.pop();
    caps_no_ext.extensions.push(Extension::APP_DATA_DICTIONARY);

    // process_welcome negative cases: duplicate PSK, 2 Reinit/Branch PSKs, mismatched GI suite,
    // Reinit PSK at epoch != 1, Reinit PSK with same group_id
    let build_crafted_welcome = |gs: GroupSecrets, gi_suite: CipherSuite, gi_epoch: u64, gi_gid: Vec<u8>, rng: &mut DetRng| -> Welcome {
        let mut gi_gc = alice.group_context().clone();
        gi_gc.cipher_suite = gi_suite;
        gi_gc.epoch = gi_epoch;
        gi_gc.group_id = gi_gid;
        let gi = make_group_info::<RustCryptoProvider>(
            SUITE_25519,
            &gi_gc,
            alice.tree(),
            &[0x11; 32],
            vec![0x22; 32],
            0,
            true,
            false,
            &kp_seed,
            rng,
        )
        .unwrap();
        let psk_secret = rmls::key_schedule::compute_psk_secret::<RustCryptoProvider>(
            SUITE_25519,
            &gs.psks
                .iter()
                .map(|p| (p.clone(), SecretBytes::from_slice(&[0x55; 32])))
                .collect::<Vec<_>>(),
        )
        .unwrap();
        let member_secret = RustCryptoProvider::hkdf_extract(
            SUITE_25519,
            gs.joiner_secret.as_slice(),
            psk_secret.as_slice(),
        );
        let welcome_secret =
            rmls::crypto::derive_secret::<RustCryptoProvider>(SUITE_25519, member_secret.as_slice(), b"welcome")
                .unwrap();
        let (wk, wn) =
            rmls::key_schedule::EpochSecrets::welcome_key_nonce::<RustCryptoProvider>(SUITE_25519, welcome_secret.as_slice())
                .unwrap();
        let enc_gi = RustCryptoProvider::aead_seal(
            SUITE_25519,
            wk.as_slice(),
            wn.as_slice(),
            &[],
            &gi.to_bytes().unwrap(),
        )
        .unwrap();
        let ct = hpke::encrypt_with_label::<RustCryptoProvider>(
            SUITE_25519,
            &kp_ok.init_key,
            b"Welcome",
            &enc_gi,
            &gs.to_bytes().unwrap(),
            rng,
        )
        .unwrap();
        let kp_ref = make_key_package_ref::<RustCryptoProvider>(SUITE_25519, &kp_ok.to_bytes().unwrap()).unwrap();
        Welcome {
            cipher_suite: SUITE_25519,
            secrets: vec![rmls::types::EncryptedGroupSecrets {
                new_member: kp_ref,
                encrypted_group_secrets: ct,
            }],
            encrypted_group_info: enc_gi,
        }
    };
    let psk_a = PreSharedKeyId {
        psk: Psk::External(b"p1".to_vec()),
        psk_nonce: vec![0xAA; 32],
    };
    let w_dup_psk = build_crafted_welcome(
        GroupSecrets {
            joiner_secret: SecretBytes::from_slice(&[0x44; 32]),
            path_secret: None,
            psks: vec![psk_a.clone(), psk_a.clone()],
        },
        SUITE_25519,
        1,
        b"g1".to_vec(),
        &mut rng,
    );
    assert_eq!(
        process_welcome::<RustCryptoProvider>(
            &w_dup_psk,
            &kp_ok,
            &kp_sec,
            None,
            None,
            &|_| Some(SecretBytes::from_slice(&[0x55; 32])),
        )
        .err(),
        Some(Error::InvalidWelcome)
    );

    let rpsk1 = PreSharedKeyId {
        psk: Psk::Resumption {
            usage: ResumptionPskUsage::Reinit,
            psk_group_id: b"old".to_vec(),
            psk_epoch: 0,
        },
        psk_nonce: vec![0x11; 32],
    };
    let rpsk2 = PreSharedKeyId {
        psk: Psk::Resumption {
            usage: ResumptionPskUsage::Branch,
            psk_group_id: b"old2".to_vec(),
            psk_epoch: 0,
        },
        psk_nonce: vec![0x22; 32],
    };
    let w_two_resump = build_crafted_welcome(
        GroupSecrets {
            joiner_secret: SecretBytes::from_slice(&[0x44; 32]),
            path_secret: None,
            psks: vec![rpsk1.clone(), rpsk2],
        },
        SUITE_25519,
        1,
        b"g1".to_vec(),
        &mut rng,
    );
    assert_eq!(
        process_welcome::<RustCryptoProvider>(
            &w_two_resump,
            &kp_ok,
            &kp_sec,
            None,
            None,
            &|_| Some(SecretBytes::from_slice(&[0x55; 32])),
        )
        .err(),
        Some(Error::InvalidWelcome)
    );

    // GroupInfo suite mismatch -> InvalidWelcome
    let w_bad_suite = build_crafted_welcome(
        GroupSecrets {
            joiner_secret: SecretBytes::from_slice(&[0x44; 32]),
            path_secret: None,
            psks: vec![],
        },
        SUITE_PQ,
        1,
        b"g1".to_vec(),
        &mut rng,
    );
    assert_eq!(
        process_welcome::<RustCryptoProvider>(&w_bad_suite, &kp_ok, &kp_sec, None, None, &|_| None)
            .err(),
        Some(Error::InvalidWelcome)
    );

    // Reinit PSK at epoch != 1 -> ReInitError; same group_id -> ReInitError
    let w_reinit_ep2 = build_crafted_welcome(
        GroupSecrets {
            joiner_secret: SecretBytes::from_slice(&[0x44; 32]),
            path_secret: None,
            psks: vec![rpsk1.clone()],
        },
        SUITE_25519,
        2,
        b"new-g".to_vec(),
        &mut rng,
    );
    assert_eq!(
        process_welcome::<RustCryptoProvider>(
            &w_reinit_ep2,
            &kp_ok,
            &kp_sec,
            None,
            None,
            &|_| Some(SecretBytes::from_slice(&[0x55; 32])),
        )
        .err(),
        Some(Error::ReInitError)
    );
    let w_reinit_same_gid = build_crafted_welcome(
        GroupSecrets {
            joiner_secret: SecretBytes::from_slice(&[0x44; 32]),
            path_secret: None,
            psks: vec![rpsk1],
        },
        SUITE_25519,
        1,
        b"old".to_vec(),
        &mut rng,
    );
    assert_eq!(
        process_welcome::<RustCryptoProvider>(
            &w_reinit_same_gid,
            &kp_ok,
            &kp_sec,
            None,
            None,
            &|_| Some(SecretBytes::from_slice(&[0x55; 32])),
        )
        .err(),
        Some(Error::ReInitError)
    );

    // Unlisted KeyPackage in non-empty Welcome MUST return NoMatchingEncryptedSecrets (kills & -> |)
    let unlisted_seed = rand_seed(&mut rng);
    let (unlisted_kp, unlisted_sec) = create_key_package::<RustCryptoProvider>(
        SUITE_25519,
        Credential::Basic(b"unlisted".to_vec()),
        &unlisted_seed,
        full_caps(SUITE_25519),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    assert_eq!(
        process_welcome::<RustCryptoProvider>(
            &w_dup_psk,
            &unlisted_kp,
            &unlisted_sec,
            None,
            None,
            &|_| None,
        )
        .err(),
        Some(Error::NoMatchingEncryptedSecrets)
    );

    // Duplicate `new_member` entries in Welcome MUST select the FIRST match (`eq & !found`),
    // succeeding when entry 0 is valid and entry 1 has a corrupted ciphertext.
    let mut alice_dup = alice.clone();
    let fm_seed = rand_seed(&mut rng);
    let (fm_kp, fm_sec) = Group::<RustCryptoProvider>::create_key_package(
        SUITE_25519,
        Credential::Basic(b"first-match".to_vec()),
        &fm_seed,
        full_caps(SUITE_25519),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let st_fm = alice_dup
        .create_commit(
            vec![Proposal::Add(Box::new(fm_kp.clone()))],
            false,
            vec![],
            false,
            Some(500),
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let w_msg = rmls::framing::MlsMessage::from_bytes(st_fm.welcome.as_ref().unwrap()).unwrap();
    let rmls::framing::MlsMessageBody::Welcome(mut dup_w) = w_msg.body else {
        panic!("expected Welcome");
    };
    let mut corrupt_second = dup_w.secrets[0].clone();
    corrupt_second.encrypted_group_secrets.ciphertext[0] ^= 0xFF;
    dup_w.secrets.push(corrupt_second);
    assert!(
        process_welcome::<RustCryptoProvider>(&dup_w, &fm_kp, &fm_sec, None, Some(500), &|_| None)
            .is_ok()
    );
}

// ============================================================================
// 6. RatchetTree (mod, codec, hash, validate) & incoming wire cap regressions
// ============================================================================

#[test]
fn tree_and_incoming_mutation_regressions() {
    let mut rng = DetRng(404);
    let (mut alice, bob, mut carol, mut dave) =
        make_four_members::<RustCryptoProvider>(SUITE_25519, &mut rng);

    // Tree accessors, PartialEq, Debug with populated hash_cache
    let mut t1 = alice.tree().clone();
    assert_eq!(t1.root(), Ok(3));
    assert!(t1.parent_node(3).is_some());
    assert!(t1.parent_node(0).is_none());
    let h_sha256 = t1.compute_and_cache_tree_hash::<RustCryptoProvider>(SUITE_25519).unwrap();
    assert!(format!("{t1:?}").contains("REDACTED"));
    assert_eq!(t1, alice.tree().clone());
    let mut t_diff = t1.clone();
    t_diff.blank_path(0).unwrap();
    assert_ne!(t1, t_diff);
    assert!(t_diff.parent_node(3).is_none());

    // Hash cache suite switch (SHA-256 -> SHA-384) & tree resize/truncation cache invalidation
    let h_sha384 = t1.compute_and_cache_tree_hash::<RustCryptoProvider>(SUITE_PQ).unwrap();
    assert_eq!(h_sha384.len(), 48);
    assert_ne!(h_sha256, h_sha384);
    // subtree_hash with mismatched suite (t1 currently cached with SUITE_PQ) falls back cleanly
    assert_eq!(
        t1.subtree_hash::<RustCryptoProvider>(SUITE_25519, 3, &[]).unwrap(),
        h_sha256
    );
    // subtree_hash with excluded leaf filtering ParentNode.unmerged_leaves & leaf exclusion
    let h_excl_all = t1.subtree_hash::<RustCryptoProvider>(SUITE_25519, 3, &[2, 3]).unwrap();
    assert_ne!(h_excl_all, h_sha256);

    // Populated ParentNode hashes differently from blank parent in fill_hash_cache AND subtree_hash
    let h_blank_root = t_diff.compute_and_cache_tree_hash::<RustCryptoProvider>(SUITE_25519).unwrap();
    assert_ne!(h_blank_root, h_sha256);
    let mut t_uncached_parent = alice.tree().clone();
    // Force uncached subtree_hash on populated parent (SUITE_PQ cache mismatch)
    let _ = t_uncached_parent.compute_and_cache_tree_hash::<RustCryptoProvider>(SUITE_PQ).unwrap();
    assert_ne!(
        t_uncached_parent.subtree_hash::<RustCryptoProvider>(SUITE_25519, 3, &[]).unwrap(),
        t_diff.subtree_hash::<RustCryptoProvider>(SUITE_25519, 3, &[]).unwrap()
    );

    // Truncation invalidates cache (remove leaves 2 & 3 -> shrinks 4 -> 2 leaves)
    let mut t_shrink = t1.clone();
    t_shrink.remove_leaf(3).unwrap();
    t_shrink.remove_leaf(2).unwrap();
    assert_eq!(t_shrink.n_leaves(), 2);
    let h_after_shrink = t_shrink.tree_hash::<RustCryptoProvider>(SUITE_25519).unwrap();
    let mut t_fresh = RatchetTree::decode_wire(&t_shrink.encode_wire().unwrap()).unwrap();
    assert_eq!(
        h_after_shrink,
        t_fresh.compute_and_cache_tree_hash::<RustCryptoProvider>(SUITE_25519).unwrap()
    );

    // remove_leaf_raw leaves empty right half -> validate_structure & validate reject EmptyRightHalfTree!
    let mut t_empty_right = t1.clone();
    t_empty_right.remove_leaf_raw(2).unwrap();
    t_empty_right.remove_leaf_raw(3).unwrap();
    assert_eq!(t_empty_right.validate_structure(), Err(Error::EmptyRightHalfTree));
    assert_eq!(
        t_empty_right.validate::<RustCryptoProvider>(SUITE_25519, alice.group_id()),
        Err(Error::EmptyRightHalfTree)
    );
    // Remove all remaining leaves -> truncate_right_halves returns InvalidTreeSize (no underflow!)
    t_empty_right.remove_leaf_raw(0).unwrap();
    t_empty_right.remove_leaf_raw(1).unwrap();
    assert_eq!(t_empty_right.truncate_right_halves(), Err(Error::InvalidTreeSize));
    // All-blank encode does not underflow
    let blank_wire = t_empty_right.encode_wire().unwrap();
    assert_eq!(RatchetTree::decode_wire(&blank_wire), Err(Error::InvalidTreeTruncation));

    // PrivateTreeKeys::remove & retain_nodes boundary (n == tree.nodes.len() dropped!)
    let mut ptk = PrivateTreeKeys::new();
    ptk.set(0, SecretArray::new([1u8; 32]));
    ptk.set(3, SecretArray::new([3u8; 32]));
    ptk.set(t1.width(), SecretArray::new([9u8; 32])); // == len!
    ptk.remove(3);
    assert!(ptk.get(3).is_none());
    assert!(ptk.get(0).is_some());
    ptk.retain_nodes(&t1);
    assert!(ptk.get(0).is_some());
    assert!(ptk.get(t1.width()).is_none());

    // 4-member commit with path_secret in Welcome:
    // Alice (leaf 0) removes Bob (leaf 1) & adds Eve (slot 1) -> Eve shares parent node 1 with Alice
    // and receives path_secret for node 1. Then Carol (leaf 2) commits with UpdatePath, encrypting
    // to parent node 1 (NOT Eve's leaf!), so Eve MUST use the key derived by apply_welcome_path_secret!
    let e_seed = rand_seed(&mut rng);
    let (eve_kp, eve_sec) = Group::<RustCryptoProvider>::create_key_package(
        SUITE_25519,
        Credential::Basic(b"eve".to_vec()),
        &e_seed,
        full_caps(SUITE_25519),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let st_ae = alice
        .create_commit(
            vec![Proposal::Remove(1), Proposal::Add(Box::new(eve_kp.clone()))],
            false,
            vec![],
            false,
            Some(500),
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let c_wire = st_ae.commit_message.clone().unwrap();
    let w_wire = st_ae.welcome.clone().unwrap();
    alice.merge_staged_commit(st_ae).unwrap();
    let _ = bob;
    for m in [&mut carol, &mut dave] {
        let ProcessedMessage::StagedCommit(sc) = m.process_message(&c_wire, Some(500), &|_| None).unwrap() else {
            panic!("expected commit");
        };
        m.merge_staged_commit(*sc).unwrap();
    }
    let mut eve = Group::<RustCryptoProvider>::join_from_welcome(
        &w_wire,
        &eve_kp,
        &eve_sec,
        None,
        GroupConfig::default(),
        &|_| None,
    )
    .unwrap();
    assert_eq!(eve.own_leaf(), 1);
    // Carol (leaf 2, right half) commits -> sets LeafNodeSource::Commit on leaf 2 (idx=4, kills idx/2 mutants)
    // AND encrypts to parent node 1 (shared by Alice & Eve), proving apply_welcome_path_secret worked!
    let st_c2 = carol
        .create_commit(vec![], false, vec![], false, Some(500), &|_| None, &mut rng)
        .unwrap();
    let c2_wire = st_c2.commit_message.clone().unwrap();
    carol.merge_staged_commit(st_c2).unwrap();
    for m in [&mut alice, &mut eve, &mut dave] {
        let ProcessedMessage::StagedCommit(sc) = m.process_message(&c2_wire, Some(500), &|_| None).unwrap() else {
            panic!("expected commit");
        };
        m.merge_staged_commit(*sc).unwrap();
    }
    assert!(ct_eq(carol.epoch_authenticator().unwrap(), eve.epoch_authenticator().unwrap()));
    // Validate tree with leaf 2 having LeafNodeSource::Commit (binds leaf_idx = 2 = 4/2 in LeafNodeTBS!)
    assert!(alice.tree().validate::<RustCryptoProvider>(SUITE_25519, alice.group_id()).is_ok());

    // Now Alice removes Dave (leaf 3) & Carol adds Frank (slot 3, NO UpdatePath) -> leaf 3 (rnode=6)
    // becomes an unmerged_leaf on root (node 3; node 5 is blank because leaf 3 was blank when Carol committed).
    // Exercises subtree_hash unmerged filtering (hash.rs) AND validate_parent_node unmerged_leaves!
    let st_rm_d = alice
        .create_commit(vec![Proposal::Remove(3)], false, vec![], false, Some(500), &|_| None, &mut rng)
        .unwrap();
    let rm_d_wire = st_rm_d.commit_message.clone().unwrap();
    alice.merge_staged_commit(st_rm_d).unwrap();
    for m in [&mut carol, &mut eve] {
        let ProcessedMessage::StagedCommit(sc) = m.process_message(&rm_d_wire, Some(500), &|_| None).unwrap() else {
            panic!("expected commit");
        };
        m.merge_staged_commit(*sc).unwrap();
    }
    // Carol commits once so node 5 & node 3 are populated parents, then adds Frank at slot 3 (unmerged leaf!)
    let st_c3 = carol
        .create_commit(vec![], false, vec![], false, Some(500), &|_| None, &mut rng)
        .unwrap();
    let c3_wire = st_c3.commit_message.clone().unwrap();
    carol.merge_staged_commit(st_c3).unwrap();
    for m in [&mut alice, &mut eve] {
        let ProcessedMessage::StagedCommit(sc) = m.process_message(&c3_wire, Some(500), &|_| None).unwrap() else {
            panic!("expected commit");
        };
        m.merge_staged_commit(*sc).unwrap();
    }
    let f_seed = rand_seed(&mut rng);
    let (frank_kp, _) = create_key_package::<RustCryptoProvider>(
        SUITE_25519,
        Credential::Basic(b"frank".to_vec()),
        &f_seed,
        full_caps(SUITE_25519),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let st_add_f = carol
        .create_commit(
            vec![Proposal::Add(Box::new(frank_kp))],
            false,
            vec![],
            false,
            Some(500),
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let add_f_wire = st_add_f.commit_message.clone().unwrap();
    carol.merge_staged_commit(st_add_f).unwrap();
    for m in [&mut alice, &mut eve] {
        let ProcessedMessage::StagedCommit(sc) = m.process_message(&add_f_wire, Some(500), &|_| None).unwrap() else {
            panic!("expected commit");
        };
        m.merge_staged_commit(*sc).unwrap();
    }
    // Root node 3 now has unmerged_leaves == [3]: validate() MUST succeed (kills validate.rs:180, 203!)
    assert_eq!(alice.tree().parent_node(3).unwrap().unmerged_leaves, vec![3]);
    assert!(alice.tree().validate::<RustCryptoProvider>(SUITE_25519, alice.group_id()).is_ok());
    // Uncached & cached subtree_hash with excluded_leaves = &[3] MUST equal an independently
    // constructed tree where leaf 3 is blank and removed from root.unmerged_leaves!
    let mut t_unm = alice.tree().clone();
    let _ = t_unm.compute_and_cache_tree_hash::<RustCryptoProvider>(SUITE_PQ).unwrap();
    let h_ex3_uncached = t_unm.subtree_hash::<RustCryptoProvider>(SUITE_25519, 3, &[3]).unwrap();
    let mut t_cached = alice.tree().clone();
    let _ = t_cached.compute_and_cache_tree_hash::<RustCryptoProvider>(SUITE_25519).unwrap();
    assert_eq!(
        t_cached.subtree_hash::<RustCryptoProvider>(SUITE_25519, 3, &[3]).unwrap(),
        h_ex3_uncached
    );
    assert_eq!(
        t_cached.subtree_hash::<RustCryptoProvider>(SUITE_25519, 1, &[3]).unwrap(),
        t_unm.subtree_hash::<RustCryptoProvider>(SUITE_25519, 1, &[3]).unwrap()
    );
    {
        let mut p3_no_unm = alice.tree().parent_node(3).unwrap().clone();
        p3_no_unm.unmerged_leaves.clear();
        let mut w = Writer::new();
        w.write_sub(|sub| {
            // RFC 9420 §7.1 trims trailing blanks on wire: 5 nodes => 4-leaf tree with node 5 and leaf 3 blank.
            let nodes: [Option<Node>; 5] = [
                Some(Node::Leaf(alice.tree().leaf(0).unwrap().clone())),
                Some(Node::Parent(alice.tree().parent_node(1).unwrap().clone())),
                Some(Node::Leaf(alice.tree().leaf(1).unwrap().clone())),
                Some(Node::Parent(p3_no_unm)),
                Some(Node::Leaf(alice.tree().leaf(2).unwrap().clone())),
            ];
            for n in &nodes {
                sub.write_option(n, |node, w2| node.encode(w2))?;
            }
            Ok(())
        })
        .unwrap();
        let t_clean = RatchetTree::decode_wire(w.as_slice()).unwrap();
        assert_eq!(t_clean.n_leaves(), 4);
        let h_clean = t_clean.subtree_hash::<RustCryptoProvider>(SUITE_25519, 3, &[]).unwrap();
        assert_eq!(h_ex3_uncached, h_clean);
    }

    // 1-member ExternalCommit self-resync on a 2-leaf tree where only leaf 1 is occupied
    // (leaf 0 is blank, leaf 1 self-removes via ExternalCommit) -> exercises truncate_to_empty_single!
    let (mut s_a, mut s_b) = make_pair::<RustCryptoProvider>(SUITE_25519, &mut rng);
    let st_rm_a = s_b
        .create_commit(vec![Proposal::Remove(0)], false, vec![], false, Some(500), &|_| None, &mut rng)
        .unwrap();
    s_b.merge_staged_commit(st_rm_a).unwrap();
    let _ = &mut s_a;
    // Now s_b has 2-leaf tree (leaf 0 blank, leaf 1 = bob); external self-resync removes leaf 1!
    assert_eq!(s_b.tree().n_leaves(), 2);
    let gi_sb = s_b.export_group_info(true, true, &mut rng).unwrap();
    let new_b_seed = rand_seed(&mut rng);
    let (resynced_b, _) = Group::<RustCryptoProvider>::join_by_external_commit(
        &gi_sb,
        None,
        Credential::Basic(b"bob".to_vec()),
        &new_b_seed,
        full_caps(SUITE_25519),
        vec![],
        vec![Proposal::Remove(1)],
        vec![],
        GroupConfig::default(),
        &|_| None,
        &mut rng,
    )
    .unwrap();
    assert_eq!(resynced_b.tree().n_leaves(), 1);
    assert_eq!(resynced_b.own_leaf(), 0);

    // Craft wire RatchetTrees to kill validate.rs & codec.rs mutants:
    let encode_raw_tree = |nodes: &[Option<Node>]| -> Vec<u8> {
        let mut w = Writer::new();
        w.write_sub(|sub| {
            for n in nodes {
                sub.write_option(n, |node, w2| node.encode(w2))?;
            }
            Ok(())
        })
        .unwrap();
        w.into_bytes()
    };

    let leaf0 = alice.tree().leaf(0).unwrap().clone();
    let leaf1 = alice.tree().leaf(1).unwrap().clone();
    let leaf2 = alice.tree().leaf(2).unwrap().clone();
    let leaf3 = alice.tree().leaf(3).unwrap().clone();
    let parent1 = alice.tree().parent_node(1).unwrap().clone();
    let parent3 = alice.tree().parent_node(3).unwrap().clone();

    // 1. 1-leaf tree decodes cleanly (kills len > 1 -> len < 1)
    let one_leaf_wire = encode_raw_tree(&[Some(Node::Leaf(leaf0.clone()))]);
    assert_eq!(RatchetTree::decode_wire(&one_leaf_wire).unwrap().n_leaves(), 1);

    // 2. Trailing blank rejected -> InvalidTreeTruncation
    let trailing_blank = encode_raw_tree(&[Some(Node::Leaf(leaf0.clone())), None]);
    assert_eq!(RatchetTree::decode_wire(&trailing_blank), Err(Error::InvalidTreeTruncation));

    // 3. 4-node wire (ending at index 3, root of 4-leaf tree, empty right half) -> EmptyRightHalfTree
    let ghost4 = encode_raw_tree(&[
        Some(Node::Leaf(leaf0.clone())),
        None,
        None,
        Some(Node::Parent(parent3.clone())),
    ]);
    assert_eq!(RatchetTree::decode_wire(&ghost4), Err(Error::EmptyRightHalfTree));

    // 4. validate_structure_for_suite: wrong leaf enc key, wrong leaf sig key, wrong parent enc key
    let mut bad_ek_leaf = leaf0.clone();
    bad_ek_leaf.encryption_key = vec![1; 16];
    let t_bad_ek = RatchetTree::new_single(bad_ek_leaf);
    assert_eq!(t_bad_ek.validate_structure_for_suite(SUITE_25519), Err(Error::InvalidKeyLength));

    let mut bad_sk_leaf = leaf0.clone();
    bad_sk_leaf.signature_key = vec![1; 16];
    let t_bad_sk = RatchetTree::new_single(bad_sk_leaf);
    assert_eq!(t_bad_sk.validate_structure_for_suite(SUITE_25519), Err(Error::InvalidKeyLength));

    let mut bad_p = parent3.clone();
    bad_p.unmerged_leaves.clear();
    bad_p.encryption_key = vec![1; 16];
    let t_bad_pek = RatchetTree::decode_wire(&encode_raw_tree(&[
        Some(Node::Leaf(leaf0.clone())),
        Some(Node::Parent(bad_p)),
        Some(Node::Leaf(leaf1.clone())),
    ]))
    .unwrap();
    assert_eq!(t_bad_pek.validate_structure_for_suite(SUITE_25519), Err(Error::InvalidKeyLength));

    // 5. check_unique_keys: duplicate leaf enc key, duplicate leaf sig key, duplicate parent enc key
    let mut dup_ek_l1 = leaf1.clone();
    dup_ek_l1.encryption_key = leaf0.encryption_key.clone();
    let t_dup_ek = RatchetTree::decode_wire(&encode_raw_tree(&[
        Some(Node::Leaf(leaf0.clone())),
        None,
        Some(Node::Leaf(dup_ek_l1)),
    ]))
    .unwrap();
    assert_eq!(t_dup_ek.check_unique_keys(), Err(Error::DuplicateKeyInTree));

    let mut dup_sk_l1 = leaf1.clone();
    dup_sk_l1.signature_key = leaf0.signature_key.clone();
    let t_dup_sk = RatchetTree::decode_wire(&encode_raw_tree(&[
        Some(Node::Leaf(leaf0.clone())),
        None,
        Some(Node::Leaf(dup_sk_l1)),
    ]))
    .unwrap();
    assert_eq!(t_dup_sk.check_unique_keys(), Err(Error::DuplicateKeyInTree));

    let mut dup_p = parent3.clone();
    dup_p.unmerged_leaves.clear();
    dup_p.encryption_key = leaf0.encryption_key.clone();
    let t_dup_p = RatchetTree::decode_wire(&encode_raw_tree(&[
        Some(Node::Leaf(leaf0.clone())),
        Some(Node::Parent(dup_p)),
        Some(Node::Leaf(leaf1.clone())),
    ]))
    .unwrap();
    assert_eq!(t_dup_p.check_unique_keys(), Err(Error::DuplicateKeyInTree));

    // 6. validate_parent_node & wire decode unmerged_leaves + parent_hash checks:
    // 6a. Unsorted / duplicate unmerged_leaves rejected at wire decode -> InvalidUnmergedLeaves
    let mut p_unsorted = parent3.clone();
    p_unsorted.unmerged_leaves = vec![2, 1];
    assert_eq!(
        RatchetTree::decode_wire(&encode_raw_tree(&[
            Some(Node::Leaf(leaf0.clone())),
            Some(Node::Parent(parent1.clone())),
            Some(Node::Leaf(leaf1.clone())),
            Some(Node::Parent(p_unsorted)),
            Some(Node::Leaf(leaf2.clone())),
            None,
            Some(Node::Leaf(leaf3.clone())),
        ])),
        Err(Error::InvalidUnmergedLeaves)
    );

    let mut p_dup_u = parent3.clone();
    p_dup_u.unmerged_leaves = vec![2, 2];
    assert_eq!(
        RatchetTree::decode_wire(&encode_raw_tree(&[
            Some(Node::Leaf(leaf0.clone())),
            Some(Node::Parent(parent1.clone())),
            Some(Node::Leaf(leaf1.clone())),
            Some(Node::Parent(p_dup_u)),
            Some(Node::Leaf(leaf2.clone())),
            None,
            Some(Node::Leaf(leaf3.clone())),
        ])),
        Err(Error::InvalidUnmergedLeaves)
    );

    // 6b. Out-of-bounds unmerged leaf (>= n_leaves) -> rejected directly at wire decode
    let mut p_oob_u = parent3.clone();
    p_oob_u.unmerged_leaves = vec![4];
    assert_eq!(
        RatchetTree::decode_wire(&encode_raw_tree(&[
            Some(Node::Leaf(leaf0.clone())),
            Some(Node::Parent(parent1.clone())),
            Some(Node::Leaf(leaf1.clone())),
            Some(Node::Parent(p_oob_u)),
            Some(Node::Leaf(leaf2.clone())),
            None,
            Some(Node::Leaf(leaf3.clone())),
        ])),
        Err(Error::InvalidUnmergedLeaves)
    );

    // 6c. Unmerged leaf pointing to a blank leaf -> rejected directly at wire decode
    let mut p_blank_u = parent3.clone();
    p_blank_u.unmerged_leaves = vec![2];
    assert_eq!(
        RatchetTree::decode_wire(&encode_raw_tree(&[
            Some(Node::Leaf(leaf0.clone())),
            Some(Node::Parent(parent1.clone())),
            Some(Node::Leaf(leaf1.clone())),
            Some(Node::Parent(p_blank_u)),
            None,
            None,
            Some(Node::Leaf(leaf3.clone())),
        ])),
        Err(Error::InvalidUnmergedLeaves)
    );

    // 6d. Unmerged leaf outside parent1's subtree (leaf 2 is in right half, not under node 1) -> rejected at wire decode
    let mut p1_wrong_sub = parent1.clone();
    p1_wrong_sub.unmerged_leaves = vec![2];
    assert_eq!(
        RatchetTree::decode_wire(&encode_raw_tree(&[
            Some(Node::Leaf(leaf0.clone())),
            Some(Node::Parent(p1_wrong_sub)),
            Some(Node::Leaf(leaf1.clone())),
            Some(Node::Parent(parent3.clone())),
            Some(Node::Leaf(leaf2.clone())),
            None,
            Some(Node::Leaf(leaf3.clone())),
        ])),
        Err(Error::InvalidUnmergedLeaves)
    );

    // 6e. Unmerged leaf in root (node 3) missing from intermediate parent (node 1) -> InvalidUnmergedLeaves
    let mut p3_missing_mid = parent3.clone();
    p3_missing_mid.unmerged_leaves = vec![1];
    let t_missing_mid = RatchetTree::decode_wire(&encode_raw_tree(&[
        Some(Node::Leaf(leaf0.clone())),
        Some(Node::Parent(parent1.clone())), // leaf 1 NOT in parent1.unmerged_leaves!
        Some(Node::Leaf(leaf1.clone())),
        Some(Node::Parent(p3_missing_mid)),
        Some(Node::Leaf(leaf2.clone())),
        None,
        Some(Node::Leaf(leaf3.clone())),
    ]))
    .unwrap();
    assert_eq!(
        t_missing_mid.validate::<RustCryptoProvider>(SUITE_25519, alice.group_id()),
        Err(Error::InvalidUnmergedLeaves)
    );

    // 6f. Root parent with non-empty parent_hash -> InvalidParentHash; non-root with wrong hash len -> InvalidParentHash
    let mut p3_nonempty_ph = parent3.clone();
    p3_nonempty_ph.parent_hash = vec![0xAA; 32];
    let t_root_ph = RatchetTree::decode_wire(&encode_raw_tree(&[
        Some(Node::Leaf(leaf0.clone())),
        Some(Node::Parent(parent1.clone())),
        Some(Node::Leaf(leaf1.clone())),
        Some(Node::Parent(p3_nonempty_ph)),
        Some(Node::Leaf(leaf2.clone())),
        None,
        Some(Node::Leaf(leaf3.clone())),
    ]))
    .unwrap();
    assert_eq!(
        t_root_ph.validate::<RustCryptoProvider>(SUITE_25519, alice.group_id()),
        Err(Error::InvalidParentHash)
    );
    let mut p1_short_ph = parent1.clone();
    p1_short_ph.parent_hash = vec![0xAA; 5]; // non-root with wrong length (kills validate.rs:154 || -> &&)
    let t_short_ph = RatchetTree::decode_wire(&encode_raw_tree(&[
        Some(Node::Leaf(leaf0.clone())),
        Some(Node::Parent(p1_short_ph)),
        Some(Node::Leaf(leaf1.clone())),
        Some(Node::Parent(parent3.clone())),
        Some(Node::Leaf(leaf2.clone())),
        None,
        Some(Node::Leaf(leaf3.clone())),
    ]))
    .unwrap();
    assert_eq!(
        t_short_ph.validate::<RustCryptoProvider>(SUITE_25519, alice.group_id()),
        Err(Error::InvalidParentHash)
    );

    // 6g. Tampered parent encryption_key -> parent_hash mismatch -> InvalidParentHash
    let mut p1_bad_ek = parent1.clone();
    let (_, fresh_p_ek) = hpke::derive_key_pair::<RustCryptoProvider>(SUITE_25519, &[0x88; 32]).unwrap();
    p1_bad_ek.encryption_key = fresh_p_ek;
    let t_bad_ph = RatchetTree::decode_wire(&encode_raw_tree(&[
        Some(Node::Leaf(leaf0.clone())),
        Some(Node::Parent(p1_bad_ek)),
        Some(Node::Leaf(leaf1.clone())),
        Some(Node::Parent(parent3.clone())),
        Some(Node::Leaf(leaf2.clone())),
        None,
        Some(Node::Leaf(leaf3.clone())),
    ]))
    .unwrap();
    assert_eq!(
        t_bad_ph.validate::<RustCryptoProvider>(SUITE_25519, alice.group_id()),
        Err(Error::InvalidParentHash)
    );

    // 6h. Valid 4-member tree with leaf 2 in unmerged_leaves of root (exercises rnode / 2 in validate_parent_node!)
    let f_seed = rand_seed(&mut rng);
    let (frank_kp, _) = create_key_package::<RustCryptoProvider>(
        SUITE_25519,
        Credential::Basic(b"frank".to_vec()),
        &f_seed,
        full_caps(SUITE_25519),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    // Alice adds Frank without UpdatePath (only Add proposal) -> Frank is placed at leaf 4 (or blank slot)
    // and added to parent unmerged_leaves; validate() must pass with unmerged leaf >= 2!
    let st_add_only = alice
        .create_commit(
            vec![Proposal::Add(Box::new(frank_kp))],
            false,
            vec![],
            false,
            Some(500),
            &|_| None,
            &mut rng,
        )
        .unwrap();
    alice.merge_staged_commit(st_add_only).unwrap();
    assert!(alice.tree().validate::<RustCryptoProvider>(SUITE_25519, alice.group_id()).is_ok());

    // 7. merge_update_path: duplicate encryption key matching pre-merge overwritten parent key -> DuplicateKeyInTree
    // Test both path-node position and leaf_node position reusing pre-merge parent1's key.
    let mut t_merge = t1.clone();
    let t1_parent1_ek = t1.parent_node(1).unwrap().encryption_key.clone();
    let mut dup_up_leaf = leaf0.clone();
    let (_, fresh1) = hpke::derive_key_pair::<RustCryptoProvider>(SUITE_25519, &[0x91; 32]).unwrap();
    let (_, fresh2) = hpke::derive_key_pair::<RustCryptoProvider>(SUITE_25519, &[0x92; 32]).unwrap();
    let (_, fresh3) = hpke::derive_key_pair::<RustCryptoProvider>(SUITE_25519, &[0x93; 32]).unwrap();
    dup_up_leaf.encryption_key = fresh1;
    let bad_up_node = UpdatePath {
        leaf_node: dup_up_leaf.clone(),
        nodes: vec![
            UpdatePathNode {
                encryption_key: t1_parent1_ek.clone(), // matches pre-merge parent1 in t1!
                encrypted_path_secret: vec![],
            },
            UpdatePathNode {
                encryption_key: fresh2.clone(),
                encrypted_path_secret: vec![],
            },
        ],
    };
    assert_eq!(
        t_merge.merge_update_path::<RustCryptoProvider>(
            SUITE_25519,
            alice.group_id(),
            0,
            &bad_up_node,
            &[],
            false,
        ),
        Err(Error::DuplicateKeyInTree)
    );
    let mut dup_up_leaf_ek = leaf0.clone();
    dup_up_leaf_ek.encryption_key = t1_parent1_ek;
    let bad_up_leaf = UpdatePath {
        leaf_node: dup_up_leaf_ek,
        nodes: vec![
            UpdatePathNode {
                encryption_key: fresh3,
                encrypted_path_secret: vec![],
            },
            UpdatePathNode {
                encryption_key: fresh2,
                encrypted_path_secret: vec![],
            },
        ],
    };
    assert_eq!(
        t_merge.merge_update_path::<RustCryptoProvider>(
            SUITE_25519,
            alice.group_id(),
            0,
            &bad_up_leaf,
            &[],
            false,
        ),
        Err(Error::DuplicateKeyInTree)
    );

    // 8. Group::process_message_detailed wire size cap: > MAX_TREE_WIRE_BYTES -> LimitExceeded,
    // == MAX_TREE_WIRE_BYTES enters decode and fails with UnsupportedProtocolVersion(0), NOT LimitExceeded!
    let over = vec![0u8; MAX_TREE_WIRE_BYTES + 1];
    assert_eq!(
        alice
            .process_message_detailed(&over, None, Default::default(), &|_| None)
            .err(),
        Some(Error::LimitExceeded)
    );
    let exact = vec![0u8; MAX_TREE_WIRE_BYTES];
    assert_eq!(
        alice
            .process_message_detailed(&exact, None, Default::default(), &|_| None)
            .err(),
        Some(Error::UnsupportedProtocolVersion(0))
    );
}
