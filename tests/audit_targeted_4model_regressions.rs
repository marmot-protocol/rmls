//! Targeted regression tests for verified findings from the 4-model adversarial audit
//! (Tracks 1–4), running across both `RustCryptoProvider` and `LibcruxPqProvider`.

use std::cell::Cell;
use std::marker::PhantomData;

use rand_core::{CryptoRng, Rng, TryCryptoRng, TryRng};
use rmls::codec::{DEFAULT_MAX_OPAQUE, Encode, Writer};
use rmls::crypto::{CryptoProvider, RustCryptoProvider};
#[cfg(feature = "libcrux-pq")]
use rmls::crypto::LibcruxPqProvider;
use rmls::extensions::{
    AppDataUpdateOp, COMP_APP_COMPONENTS, COMP_SAFE_AAD, ComponentData, ExtensionSite,
    apply_app_data_updates, apply_app_data_updates_with_processor, encode_component_list,
    encode_dictionary, safe_aad_enabled, validate_extensions, validate_message_aad,
};
use rmls::group::{
    ExternalCommitOptions, Group, GroupConfig, ProcessMessageOptions, ProcessedMessage,
    StagedCommit,
};
use rmls::proposals::{MAX_PENDING_BYTES, PendingProposal, Proposal, ProposalQueue, ReInitProposal};
use rmls::tree::RatchetTree;
use rmls::types::{
    Capabilities, CipherSuite, Credential, Error, Extension, Lifetime, MAX_EXTENSIONS, MAX_PSKS,
    Node, ParentNode, PreSharedKeyId, ProtocolVersion, Psk, RequiredCapabilities,
    ResumptionPskUsage, SecretArray, SecretBytes, Sender,
};

thread_local! {
    static VERIFY_RAW_COUNT: Cell<usize> = const { Cell::new(0) };
}

struct CountingProvider<P: CryptoProvider>(PhantomData<P>);

impl<P: CryptoProvider> CryptoProvider for CountingProvider<P> {
    fn hash(suite: CipherSuite, data: &[u8]) -> Vec<u8> {
        P::hash(suite, data)
    }
    fn hmac(suite: CipherSuite, key: &[u8], data: &[u8]) -> rmls::types::Result<Vec<u8>> {
        P::hmac(suite, key, data)
    }
    fn hkdf_extract(suite: CipherSuite, salt: &[u8], ikm: &[u8]) -> SecretBytes {
        P::hkdf_extract(suite, salt, ikm)
    }
    fn hkdf_expand(
        suite: CipherSuite,
        prk: &[u8],
        info: &[u8],
        out_len: usize,
    ) -> rmls::types::Result<SecretBytes> {
        P::hkdf_expand(suite, prk, info, out_len)
    }
    fn aead_seal(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        plaintext: &[u8],
    ) -> rmls::types::Result<Vec<u8>> {
        P::aead_seal(suite, key, nonce, aad, plaintext)
    }
    fn aead_open(
        suite: CipherSuite,
        key: &[u8],
        nonce: &[u8],
        aad: &[u8],
        ciphertext: &[u8],
    ) -> rmls::types::Result<Vec<u8>> {
        P::aead_open(suite, key, nonce, aad, ciphertext)
    }
    fn x25519_public(sk: &[u8; 32]) -> [u8; 32] {
        P::x25519_public(sk)
    }
    fn x25519_dh(sk: &[u8; 32], pk: &[u8; 32]) -> rmls::types::Result<SecretArray<32>> {
        P::x25519_dh(sk, pk)
    }
    fn mlkem768_pk_from_seed(seed64: &[u8; 64]) -> Vec<u8> {
        P::mlkem768_pk_from_seed(seed64)
    }
    fn mlkem768_validate_pk(ek: &[u8]) -> rmls::types::Result<()> {
        P::mlkem768_validate_pk(ek)
    }
    fn mlkem768_encaps(
        ek: &[u8],
        seed32: &[u8; 32],
    ) -> rmls::types::Result<(Vec<u8>, SecretArray<32>)> {
        P::mlkem768_encaps(ek, seed32)
    }
    fn mlkem768_decaps(seed64: &[u8; 64], ct: &[u8]) -> rmls::types::Result<SecretArray<32>> {
        P::mlkem768_decaps(seed64, ct)
    }
    fn sig_public_key(suite: CipherSuite, seed32: &[u8; 32]) -> Vec<u8> {
        P::sig_public_key(suite, seed32)
    }
    fn validate_sig_key(suite: CipherSuite, pk: &[u8]) -> rmls::types::Result<()> {
        P::validate_sig_key(suite, pk)
    }
    fn sign_raw(
        suite: CipherSuite,
        seed32: &[u8; 32],
        msg: &[u8],
        rng: &mut impl CryptoRng,
    ) -> rmls::types::Result<Vec<u8>> {
        P::sign_raw(suite, seed32, msg, rng)
    }
    fn verify_raw(
        suite: CipherSuite,
        pk: &[u8],
        msg: &[u8],
        sig: &[u8],
    ) -> rmls::types::Result<()> {
        VERIFY_RAW_COUNT.with(|c| c.set(c.get() + 1));
        P::verify_raw(suite, pk, msg, sig)
    }
}

struct DetRng(u64);
impl TryRng for DetRng {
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
impl TryCryptoRng for DetRng {}

fn full_caps(suite: CipherSuite) -> Capabilities {
    let mut c = Capabilities::default_for_suite(suite);
    c.extensions = vec![Extension::APP_DATA_DICTIONARY, 0xff01, 0xff02];
    c.proposals = vec![8, 9, 10];
    c
}

fn default_lt() -> Lifetime {
    Lifetime {
        not_before: 100,
        not_after: 10_000,
    }
}

fn make_pair<P: CryptoProvider>(
    suite: CipherSuite,
    rng: &mut DetRng,
    leaf_exts: Vec<Extension>,
    gc_exts: Vec<Extension>,
) -> (Group<P>, Group<P>, [u8; 32], [u8; 32]) {
    let mut sa = [0u8; 32];
    let mut sb = [0u8; 32];
    rng.fill_bytes(&mut sa);
    rng.fill_bytes(&mut sb);
    let mut alice = Group::<P>::create(
        suite,
        b"audit-4m-gid".to_vec(),
        Credential::Basic(b"alice".to_vec()),
        &sa,
        full_caps(suite),
        default_lt(),
        leaf_exts.clone(),
        gc_exts,
        GroupConfig::default(),
        rng,
    )
    .unwrap();
    let (b_kp, b_sec) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &sb,
        full_caps(suite),
        default_lt(),
        leaf_exts,
        vec![],
        rng,
    )
    .unwrap();
    let aad = rmls::extensions::empty_aad(&alice.group_context().extensions).unwrap();
    let st = alice
        .create_commit(
            vec![Proposal::Add(Box::new(b_kp.clone()))],
            false,
            aad,
            false,
            Some(500),
            &|_| None,
            rng,
        )
        .unwrap();
    let welcome = st.welcome.clone().unwrap();
    alice.merge_staged_commit(st).unwrap();
    let bob = Group::<P>::join_from_welcome(
        &welcome,
        &b_kp,
        &b_sec,
        None,
        GroupConfig::default(),
        &|_| None,
    )
    .unwrap();
    (alice, bob, sa, sb)
}

/// V1 (Track 1 F1): Draft-11 §5 SafeAAD absent-list semantics & implicit built-in support.
fn run_v1_empty_safe_aad_semantics<P: CryptoProvider>(suite: CipherSuite) {
    let mut rng = DetRng(0x4a01);
    let empty_safe_aad_gc = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[
            ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[COMP_SAFE_AAD]).unwrap(),
            },
            ComponentData {
                component_id: COMP_SAFE_AAD,
                data: encode_component_list(&[]).unwrap(),
            },
        ])
        .unwrap(),
    }];

    let mut sa = [0u8; 32];
    let mut sb = [0u8; 32];
    let mut sc = [0u8; 32];
    rng.fill_bytes(&mut sa);
    rng.fill_bytes(&mut sb);
    rng.fill_bytes(&mut sc);

    // Creator with empty leaf_extensions (capabilities still advertise APP_DATA_DICTIONARY)
    let mut alice = Group::<P>::create(
        suite,
        b"v1-safe-aad".to_vec(),
        Credential::Basic(b"alice".to_vec()),
        &sa,
        full_caps(suite),
        default_lt(),
        vec![],
        empty_safe_aad_gc,
        GroupConfig::default(),
        &mut rng,
    )
    .expect("creator advertising APP_DATA_DICTIONARY supports empty SafeAAD implicitly");

    // SafeAAD framing MUST still be active (empty [] AAD rejected, [0x00] accepted)
    assert_eq!(
        alice.create_application_message(b"hi", vec![], &mut rng).err(),
        Some(Error::InvalidSafeAad)
    );

    // Bob advertises APP_DATA_DICTIONARY in capabilities but omits LeafNode AppDataDictionary
    let (bob_kp, bob_sec) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &sb,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();

    // Carol omits APP_DATA_DICTIONARY from capabilities -> MUST be rejected!
    let mut no_dict_caps = Capabilities::default_for_suite(suite);
    no_dict_caps.extensions.clear();
    let (carol_kp, _) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"carol".to_vec()),
        &sc,
        no_dict_caps,
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    assert_eq!(
        alice
            .create_commit(
                vec![Proposal::Add(Box::new(carol_kp))],
                false,
                vec![0x00],
                false,
                Some(500),
                &|_| None,
                &mut rng,
            )
            .err(),
        Some(Error::UnsupportedExtension(Extension::APP_DATA_DICTIONARY))
    );

    // Adding Bob MUST succeed per draft-11 §5!
    let st = alice
        .create_commit(
            vec![Proposal::Add(Box::new(bob_kp.clone()))],
            false,
            vec![0x00],
            false,
            Some(500),
            &|_| None,
            &mut rng,
        )
        .expect("leaf omitting optional dictionary entries must be accepted for empty SafeAAD");
    let welcome = st.welcome.clone().unwrap();
    alice.merge_staged_commit(st).unwrap();
    let mut bob = Group::<P>::join_from_welcome(
        &welcome,
        &bob_kp,
        &bob_sec,
        None,
        GroupConfig::default(),
        &|_| None,
    )
    .unwrap();

    let msg = alice
        .create_application_message(b"safe-aad-ok", vec![0x00], &mut rng)
        .unwrap();
    match bob.process_message(&msg, Some(500), &|_| None).unwrap() {
        ProcessedMessage::Application { plaintext, .. } => assert_eq!(plaintext, b"safe-aad-ok"),
        _ => panic!("expected application message"),
    }

    // Now test NON-EMPTY SafeAAD requirement (component 0x1001): Bob without 0x1001 MUST fail!
    let nonempty_safe_aad_gc = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[
            ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[0x1001]).unwrap(),
            },
            ComponentData {
                component_id: COMP_SAFE_AAD,
                data: encode_component_list(&[0x1001]).unwrap(),
            },
        ])
        .unwrap(),
    }];
    let leaf_with_1001 = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[
            ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[0x1001]).unwrap(),
            },
            ComponentData {
                component_id: COMP_SAFE_AAD,
                data: encode_component_list(&[0x1001]).unwrap(),
            },
        ])
        .unwrap(),
    }];
    let mut alice2 = Group::<P>::create(
        suite,
        b"v1-safe-aad-nonempty".to_vec(),
        Credential::Basic(b"alice2".to_vec()),
        &sa,
        full_caps(suite),
        default_lt(),
        leaf_with_1001,
        nonempty_safe_aad_gc,
        GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    assert_eq!(
        alice2
            .create_commit(
                vec![Proposal::Add(Box::new(bob_kp))],
                false,
                vec![0x00],
                false,
                Some(500),
                &|_| None,
                &mut rng,
            )
            .err(),
        Some(Error::MissingRequiredComponent(0x1001))
    );
}

/// V2 (Track 2 F1): Total encoded GroupContext.extensions MUST NOT exceed DEFAULT_MAX_OPAQUE (16 MiB).
fn run_v2_group_context_extensions_size_cap<P: CryptoProvider>(suite: CipherSuite) {
    let mut rng = DetRng(0x4a02);
    let big_ext_a = Extension {
        extension_type: 0xff01,
        extension_data: vec![0xaa; 9 * 1024 * 1024],
    };
    let big_ext_b = Extension {
        extension_type: 0xff02,
        extension_data: vec![0xbb; 9 * 1024 * 1024],
    };
    assert_eq!(
        validate_extensions(&[big_ext_a.clone(), big_ext_b.clone()], ExtensionSite::GroupContext)
            .err(),
        Some(Error::LimitExceeded)
    );

    // Group with 0x1001 declared in AppDataDictionary; add 9 MiB custom ext in epoch 1, then
    // attempt 9 MiB AppDataUpdate in epoch 2 -> combined GroupContext.extensions > 16 MiB -> MUST fail!
    let leaf_dict = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[0x1001]).unwrap(),
        }])
        .unwrap(),
    }];
    let (mut alice, mut bob, _, _) = make_pair::<P>(suite, &mut rng, leaf_dict.clone(), leaf_dict);
    let mac_key = [0x22u8; 32];

    let mut gce_exts = alice.group_context().extensions.clone();
    gce_exts.push(big_ext_a);
    let st1 = alice
        .create_commit(
            vec![Proposal::GroupContextExtensions(gce_exts)],
            false,
            vec![],
            false,
            Some(500),
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let c1 = st1.commit_message.clone().unwrap();
    alice.merge_staged_commit(st1).unwrap();
    match bob.process_message(&c1, Some(500), &|_| None).unwrap() {
        ProcessedMessage::StagedCommit(sc) => bob.merge_staged_commit(*sc).unwrap(),
        _ => panic!("expected staged commit"),
    }

    let snap_before = alice.snapshot(&mac_key).unwrap();
    let err = alice
        .create_commit(
            vec![Proposal::AppDataUpdate {
                component_id: 0x1001,
                op: AppDataUpdateOp::Update(vec![0xcc; 9 * 1024 * 1024]),
            }],
            false,
            vec![],
            false,
            Some(500),
            &|_| None,
            &mut rng,
        )
        .err();
    assert_eq!(err, Some(Error::LimitExceeded));
    assert_eq!(
        alice.snapshot(&mac_key).unwrap().as_slice(),
        snap_before.as_slice()
    );

    // Snapshot remains restorable!
    let restored = Group::<P>::restore(snap_before.as_slice(), &mac_key, None, 0, 0).unwrap();
    assert_eq!(restored.epoch(), alice.epoch());
}

/// V3 & V4 (Track 2 F2 & F3): Oversized outbound proposals and application messages MUST be
/// rejected before mutating queue, revision, or send ratchet.
fn run_v3_v4_oversized_outbound_atomicity<P: CryptoProvider>(suite: CipherSuite) {
    let mut rng = DetRng(0x4a03);
    let (mut alice, _bob, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
    let mac_key = [0x33u8; 32];

    // V3: Oversized public and private proposals
    let snap0 = alice.snapshot(&mac_key).unwrap();
    for as_private in [false, true] {
        let oversized_prop = Proposal::AppEphemeral {
            component_id: 0x1001,
            data: vec![0x55; DEFAULT_MAX_OPAQUE + 1],
        };
        assert_eq!(
            alice
                .send_proposal(oversized_prop, vec![], as_private, &mut rng)
                .err(),
            Some(Error::LimitExceeded)
        );
        assert!(alice.pending_proposals().is_empty());
        assert_eq!(alice.snapshot(&mac_key).unwrap().as_slice(), snap0.as_slice());

        // Near-boundary proposal whose payload is <= 16 MiB but whose full wire message exceeds 16 MiB
        let near_boundary_prop = Proposal::AppEphemeral {
            component_id: 0x1001,
            data: vec![0x66; DEFAULT_MAX_OPAQUE - 16],
        };
        assert_eq!(
            alice
                .send_proposal(near_boundary_prop, vec![], as_private, &mut rng)
                .err(),
            Some(Error::LimitExceeded)
        );
        assert!(alice.pending_proposals().is_empty());
        assert_eq!(alice.snapshot(&mac_key).unwrap().as_slice(), snap0.as_slice());
    }

    // V4: Oversized application message (both > 16 MiB and near-boundary where framing/tag exceeds 16 MiB)
    for len in [DEFAULT_MAX_OPAQUE + 1, DEFAULT_MAX_OPAQUE - 16] {
        let payload = vec![0x77; len];
        assert_eq!(
            alice
                .create_application_message(&payload, vec![], &mut rng)
                .err(),
            Some(Error::LimitExceeded)
        );
        assert_eq!(alice.snapshot(&mac_key).unwrap().as_slice(), snap0.as_slice());
    }
}

/// V5 (Track 3 F1): Out-of-subtree `unmerged_leaves` rejected at decode & validate_structure,
/// and sorted-slice `subtree_hash` / `validate` works correctly on valid unmerged trees.
fn run_v5_unmerged_leaves_subtree_check<P: CryptoProvider>(suite: CipherSuite) {
    let mut rng = DetRng(0x4a05);
    let (mut alice, mut bob, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
    // Add a 3rd & 4th member so we have a 4-leaf tree with real internal parent nodes (idx 1, 3, 5)
    let mut sc = [0u8; 32];
    let mut sd = [0u8; 32];
    rng.fill_bytes(&mut sc);
    rng.fill_bytes(&mut sd);
    let (c_kp, _) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"carol".to_vec()),
        &sc,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let (d_kp, _) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"dave".to_vec()),
        &sd,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let st = alice
        .create_commit(
            vec![Proposal::Add(Box::new(c_kp)), Proposal::Add(Box::new(d_kp))],
            false,
            vec![],
            false,
            Some(500),
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let c_wire = st.commit_message.clone().unwrap();
    alice.merge_staged_commit(st).unwrap();
    match bob.process_message(&c_wire, Some(500), &|_| None).unwrap() {
        ProcessedMessage::StagedCommit(sc_bob) => bob.merge_staged_commit(*sc_bob).unwrap(),
        _ => panic!("expected staged commit"),
    }

    // Valid tree with unmerged leaves (Carol=2, Dave=3 unmerged under root 3) passes validate!
    let valid_tree = alice.tree();
    valid_tree
        .validate::<P>(suite, &alice.group_context().group_id)
        .expect("valid tree with unmerged leaves must pass");

    // Forge a wire RatchetTree where parent node 5 (right subtree: leaves {2, 3}) has
    // unmerged_leaves = [0] (leaf 0 is in left subtree, NOT under node 5!).
    let mut wire_nodes: Vec<Option<Node>> = valid_tree
        .nodes()
        .iter()
        .map(|n| n.as_deref().cloned())
        .collect();
    let mut dummy_pk = vec![0x42u8; suite.hpke_pk_len()];
    dummy_pk[0] ^= 0xff;
    wire_nodes[5] = Some(Node::Parent(ParentNode {
        encryption_key: dummy_pk,
        parent_hash: vec![],
        unmerged_leaves: vec![0], // out of subtree for node 5!
    }));
    let mut w = Writer::new();
    w.write_sub(|sub| {
        for maybe in &wire_nodes {
            sub.write_option(maybe, |n, w2| n.encode(w2))?;
        }
        Ok(())
    })
    .unwrap();
    let forged_wire = w.into_bytes();

    assert_eq!(
        RatchetTree::decode_wire(&forged_wire).err(),
        Some(Error::InvalidUnmergedLeaves)
    );
}

/// V6 & V9 (Track 3 F2 & F5): Zero-copy `AppDataDictionary` scanning for `safe_aad_enabled`,
/// `validate_message_aad`, and `validate_tree_capabilities` with a large dictionary.
fn run_v6_v9_large_dictionary_zero_copy<P: CryptoProvider>(suite: CipherSuite) {
    let mut rng = DetRng(0x4a06);
    let big_dict_gc = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[
            ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[0x1001]).unwrap(),
            },
            ComponentData {
                component_id: COMP_SAFE_AAD,
                data: encode_component_list(&[]).unwrap(),
            },
            ComponentData {
                component_id: 0x1001,
                data: vec![0x99; 4 * 1024 * 1024], // 4 MiB application component
            },
        ])
        .unwrap(),
    }];
    let leaf_dict = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[0x1001]).unwrap(),
        }])
        .unwrap(),
    }];

    assert!(safe_aad_enabled(&big_dict_gc).unwrap());
    validate_message_aad(&big_dict_gc, &[0x00]).unwrap();
    assert_eq!(
        validate_message_aad(&big_dict_gc, &[]).err(),
        Some(Error::InvalidSafeAad)
    );

    // Public `safe_aad_enabled` MUST still reject malformed component payloads & undeclared IDs!
    let malformed_empty_safe_aad = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[ComponentData {
            component_id: COMP_SAFE_AAD,
            data: vec![], // invalid: missing varint length prefix for ComponentList
        }])
        .unwrap(),
    }];
    assert!(safe_aad_enabled(&malformed_empty_safe_aad).is_err());

    let undeclared_comp_dict = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[
            ComponentData {
                component_id: COMP_SAFE_AAD,
                data: encode_component_list(&[]).unwrap(),
            },
            ComponentData {
                component_id: 0x1001, // undeclared: missing COMP_APP_COMPONENTS!
                data: vec![1, 2, 3],
            },
        ])
        .unwrap(),
    }];
    assert_eq!(
        safe_aad_enabled(&undeclared_comp_dict).err(),
        Some(Error::MissingRequiredComponent(0x1001))
    );

    let (mut alice, mut bob, _, _) =
        make_pair::<P>(suite, &mut rng, leaf_dict, big_dict_gc.clone());
    // Send & process 64 messages cleanly without cloning 4 MiB dictionary per packet
    for _ in 0..64 {
        let m = alice
            .create_application_message(b"ping", vec![0x00], &mut rng)
            .unwrap();
        match bob.process_message(&m, Some(500), &|_| None).unwrap() {
            ProcessedMessage::Application { plaintext, .. } => assert_eq!(plaintext, b"ping"),
            _ => panic!("expected app msg"),
        }
    }
}

/// V7 (Track 3 F3): `select_and_apply_commit_proposals` greedy fallback performs O(P) signature
/// verifications (not O(P^2)), rejects corrupted inline signatures, and matches left-to-right
/// greedy precedence across interleaved expired & colliding Adds.
fn run_v7_select_fallback_correctness_and_speed<P: CryptoProvider>(suite: CipherSuite) {
    let mut rng = DetRng(0x4a07);
    let (mut alice, mut bob, _, _) =
        make_pair::<CountingProvider<P>>(suite, &mut rng, vec![], vec![]);

    // Queue 16 valid Adds interleaved with 4 expired Adds (at positions 0, 5, 10, 15) plus
    // 1 duplicate-key Add and 1 poisoned GCE (unsupported RequiredCapabilities).
    let mut valid_refs = Vec::new();
    let mut expired_refs = Vec::new();
    let mut dup_kp_opt = None;
    for i in 0u32..20 {
        let mut seed = [0u8; 32];
        rng.fill_bytes(&mut seed);
        let is_expired = i % 5 == 0;
        let lt = if is_expired {
            Lifetime {
                not_before: 100,
                not_after: 400, // expired at now=500
            }
        } else {
            default_lt()
        };
        let (kp, _) = Group::<CountingProvider<P>>::create_key_package(
            suite,
            Credential::Basic(format!("member-{i}").into_bytes()),
            &seed,
            full_caps(suite),
            lt,
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        if i == 1 {
            dup_kp_opt = Some(kp.clone());
        }
        let (wire, pref) = bob
            .send_proposal(Proposal::Add(Box::new(kp)), vec![], false, &mut rng)
            .unwrap();
        alice.process_message(&wire, None, &|_| None).unwrap();
        if is_expired {
            expired_refs.push(pref);
        } else {
            valid_refs.push(pref);
        }
    }

    // Queue a duplicate-key Add (same KP as member-1 with distinct AAD -> distinct ProposalRef).
    let (dup_wire, dup_ref) = bob
        .send_proposal(
            Proposal::Add(Box::new(dup_kp_opt.unwrap())),
            b"dup-aad".to_vec(),
            false,
            &mut rng,
        )
        .unwrap();
    alice.process_message(&dup_wire, Some(500), &|_| None).unwrap();

    // Poisoned GCE requiring unsupported extension 0xeeee (forces greedy fallback).
    let bad_req = RequiredCapabilities {
        extension_types: vec![0xeeee],
        proposal_types: vec![],
        credential_types: vec![],
    };
    let (gce_wire, gce_ref) = bob
        .send_proposal(
            Proposal::GroupContextExtensions(vec![Extension {
                extension_type: Extension::REQUIRED_CAPABILITIES,
                extension_data: bad_req.to_bytes().unwrap(),
            }]),
            vec![],
            false,
            &mut rng,
        )
        .unwrap();
    alice.process_message(&gce_wire, Some(500), &|_| None).unwrap();

    // Corrupted-signature inline Add entering fallback MUST fail with InvalidSignature!
    let mut bad_seed = [0u8; 32];
    rng.fill_bytes(&mut bad_seed);
    let (mut bad_kp, _) = Group::<CountingProvider<P>>::create_key_package(
        suite,
        Credential::Basic(b"bad-sig".to_vec()),
        &bad_seed,
        full_caps(suite),
        default_lt(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    bad_kp.signature[0] ^= 0xff;
    assert_eq!(
        alice
            .create_commit(
                vec![Proposal::Add(Box::new(bad_kp))],
                true,
                vec![],
                false,
                Some(500),
                &|_| None,
                &mut rng,
            )
            .err(),
        Some(Error::InvalidSignature)
    );

    // Measure verify_raw calls during fallback commit over 20 Adds + 1 bad GCE:
    // O(P^2) naive fallback would perform >= 16*17 = 272+ verifications; O(P) pre-verification
    // performs at most 2 * 21 (fast path fails on GCE before Adds, then 1 pre-verify pass <= 44).
    VERIFY_RAW_COUNT.with(|c| c.set(0));
    let st = alice
        .create_commit(vec![], true, vec![], false, Some(500), &|_| None, &mut rng)
        .expect("fallback must skip bad GCE, expired Adds, and dup Add while committing 16 valid Adds");
    let verifications = VERIFY_RAW_COUNT.with(|c| c.get());
    assert!(
        verifications <= 88,
        "V7 regression: expected O(P) <= 88 verify_raw calls, got {verifications}"
    );
    assert_eq!(st.added_leaves.len(), 16);
    assert!(st.skipped_proposal_refs.contains(&gce_ref));
    assert!(st.skipped_proposal_refs.contains(&dup_ref));
    for r in &expired_refs {
        assert!(st.skipped_proposal_refs.contains(r));
    }
    for r in &valid_refs {
        assert!(!st.skipped_proposal_refs.contains(r));
    }
}

/// V8 (Track 3 F4): `apply_commit_proposals` MUST enforce `MAX_PSKS` (1024) and reject duplicate PSKs.
fn run_v8_psk_cap_and_dedup<P: CryptoProvider>(suite: CipherSuite) {
    let mut rng = DetRng(0x4a08);
    let (mut alice, _, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
    let nh = suite.hash_len();

    // MAX_PSKS + 1 distinct external PSKs -> MUST return LimitExceeded
    let mut too_many_psks = Vec::with_capacity(MAX_PSKS + 1);
    for i in 0..=(MAX_PSKS as u32) {
        too_many_psks.push(Proposal::PreSharedKey(PreSharedKeyId {
            psk: Psk::External(i.to_be_bytes().to_vec()),
            psk_nonce: vec![0x11; nh],
        }));
    }
    assert_eq!(
        alice
            .create_commit(
                too_many_psks,
                false,
                vec![],
                false,
                Some(500),
                &|_| Some(SecretBytes::from_slice(&vec![0x22; nh])),
                &mut rng,
            )
            .err(),
        Some(Error::LimitExceeded)
    );

    // Duplicate PSK in Commit -> MUST return DuplicateProposal
    let pid = PreSharedKeyId {
        psk: Psk::External(b"dup-psk".to_vec()),
        psk_nonce: vec![0x33; nh],
    };
    assert_eq!(
        alice
            .create_commit(
                vec![
                    Proposal::PreSharedKey(pid.clone()),
                    Proposal::PreSharedKey(pid),
                ],
                false,
                vec![],
                false,
                Some(500),
                &|_| Some(SecretBytes::from_slice(&vec![0x44; nh])),
                &mut rng,
            )
            .err(),
        Some(Error::DuplicateProposal)
    );
}

/// V10 (Track 3 F6): Full `0x0020` (ML-DSA-44 + X-Wing) lifecycle on a 256 KiB stack thread,
/// exercising cached signing in `encap_path` & `make_group_info`, boxed `StagedCommit::next_group`,
/// `StagedCommit::import_verified`, external commit, and resumption group creation.
fn run_v10_stack_budget_0x0020<P: CryptoProvider + Send + 'static>() {
    let handle = std::thread::Builder::new()
        .name("rmls-256k-0x0020".into())
        .stack_size(256 * 1024)
        .spawn(|| {
            let suite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;
            let mut rng = DetRng(0x4a10);
            let mac_key = [0x99u8; 32];
            let (mut alice, mut bob, sa, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);

            // Export GroupInfo & external joiner Carol
            let gi = alice.export_group_info(true, true, &mut rng).unwrap();
            let mut sc = [0u8; 32];
            rng.fill_bytes(&mut sc);
            let (carol, ext_commit) = Group::<P>::join_by_external_commit_with_options(
                &gi,
                None,
                Credential::Basic(b"carol".to_vec()),
                &sc,
                full_caps(suite),
                vec![],
                vec![],
                vec![],
                GroupConfig::default(),
                ExternalCommitOptions::default(),
                &|_| None,
                &mut rng,
            )
            .unwrap();
            assert_eq!(carol.epoch(), 2);

            // Process external commit on Alice, export/import_verified StagedCommit, merge
            let st_alice = match alice
                .process_message_with_options(
                    &ext_commit,
                    Some(500),
                    ProcessMessageOptions::default(),
                    &|_| None,
                )
                .unwrap()
            {
                ProcessedMessage::StagedCommit(sc_a) => *sc_a,
                _ => panic!("expected staged commit"),
            };
            let exported = st_alice.export(&mac_key, b"aad").unwrap();
            let imported =
                StagedCommit::<P>::import_verified(exported.as_slice(), &mac_key, b"aad", 0)
                    .unwrap();
            alice.merge_staged_commit(imported).unwrap();
            match bob.process_message(&ext_commit, Some(500), &|_| None).unwrap() {
                ProcessedMessage::StagedCommit(sc_b) => bob.merge_staged_commit(*sc_b).unwrap(),
                _ => panic!("expected staged commit"),
            }

            // ReInit -> create_resumption_group on 0x0020
            let reinit = ReInitProposal {
                group_id: b"reinit-0x0020".to_vec(),
                version: ProtocolVersion::Mls10,
                cipher_suite: suite,
                extensions: vec![],
            };
            let st_r = alice
                .create_commit(
                    vec![Proposal::ReInit(reinit)],
                    false,
                    vec![],
                    false,
                    Some(500),
                    &|_| None,
                    &mut rng,
                )
                .unwrap();
            alice.merge_staged_commit(st_r).unwrap();
            let mut sb2 = [0u8; 32];
            let mut sc2 = [0u8; 32];
            rng.fill_bytes(&mut sb2);
            rng.fill_bytes(&mut sc2);
            let (b2_kp, _) = Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"bob".to_vec()),
                &sb2,
                full_caps(suite),
                default_lt(),
                vec![],
                vec![],
                &mut rng,
            )
            .unwrap();
            let (c2_kp, _) = Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"carol".to_vec()),
                &sc2,
                full_caps(suite),
                default_lt(),
                vec![],
                vec![],
                &mut rng,
            )
            .unwrap();
            let (new_group, _welcome) = Group::<P>::create_resumption_group(
                &alice,
                ResumptionPskUsage::Reinit,
                b"reinit-0x0020".to_vec(),
                suite,
                vec![],
                Credential::Basic(b"alice".to_vec()),
                &sa,
                full_caps(suite),
                default_lt(),
                vec![],
                vec![b2_kp, c2_kp],
                Some(500),
                GroupConfig::default(),
                &mut rng,
            )
            .unwrap();
            assert_eq!(new_group.epoch(), 1);
            let snap = new_group.snapshot(&mac_key).unwrap();
            let _restored =
                Group::<P>::restore_verified(snap.as_slice(), &mac_key, None, 0, 0).unwrap();
        })
        .unwrap();
    handle.join().expect("0x0020 full lifecycle must fit on 256 KiB stack");
}

/// V11 (Track 3 F7 + Round 1 review regressions): `apply_app_data_updates` rejects > MAX_EXTENSIONS
/// immediately while allowing valid 256-entry swaps in both ID orders (Y < X and Y > X), preserves
/// `AppComponentProcessor` first-appearance order, and `ProposalQueue` enforces `MAX_PENDING_BYTES`
/// even after direct in-place mutation of `pub pending`.
fn run_v11_app_updates_cap_and_queue_accounting() {
    // > MAX_EXTENSIONS distinct AppDataUpdate component IDs -> immediate LimitExceeded
    let updates: Vec<(u16, AppDataUpdateOp)> = (0..=(MAX_EXTENSIONS as u16))
        .map(|i| (0x2000 + i, AppDataUpdateOp::Update(vec![1])))
        .collect();
    assert_eq!(
        apply_app_data_updates(&[], &updates).err(),
        Some(Error::LimitExceeded)
    );

    // Valid 256-entry dictionary swap in BOTH orders:
    // Case A: Y < X (add 0x2000, remove 0x20ff) — would fail if checked mid-loop in ascending ID order!
    // Case B: Y > X (remove 0x2001, add 0x2100).
    let mut declared_ids: Vec<u16> = (0x2001u16..=0x20ffu16).collect(); // 255 existing components
    declared_ids.insert(0, 0x2000); // Y < X pre-declared in app_components
    let mut full_entries = vec![ComponentData {
        component_id: COMP_APP_COMPONENTS,
        data: encode_component_list(&declared_ids).unwrap(),
    }];
    for cid in 0x2001u16..=0x20ffu16 {
        full_entries.push(ComponentData {
            component_id: cid,
            data: vec![1],
        });
    }
    assert_eq!(full_entries.len(), MAX_EXTENSIONS); // 1 + 255 = 256
    let full_gc_a = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&full_entries).unwrap(),
    }];
    // Swap Y=0x2000 < X=0x20ff -> resulting len is still 256 -> MUST succeed!
    let swapped_a = apply_app_data_updates(
        &full_gc_a,
        &[
            (0x2000, AppDataUpdateOp::Update(vec![9])),
            (0x20ff, AppDataUpdateOp::Remove),
        ],
    )
    .expect("256-entry swap with Y < X must succeed");
    assert_eq!(swapped_a.len(), 1);

    // Swap Y=0x2100 > X=0x2001 -> resulting len is still 256 -> MUST succeed!
    let mut declared_ids_b: Vec<u16> = (0x2001u16..=0x20ffu16).collect();
    declared_ids_b.push(0x2100);
    full_entries[0].data = encode_component_list(&declared_ids_b).unwrap();
    let full_gc_b = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&full_entries).unwrap(),
    }];
    let swapped_b = apply_app_data_updates(
        &full_gc_b,
        &[
            (0x2001, AppDataUpdateOp::Remove),
            (0x2100, AppDataUpdateOp::Update(vec![8])),
        ],
    )
    .expect("256-entry swap with Y > X must succeed");
    assert_eq!(swapped_b.len(), 1);

    // Preserve first-appearance callback order in AppComponentProcessor (0x3002 before 0x3001)
    let order_gc = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: encode_dictionary(&[ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[0x3001, 0x3002]).unwrap(),
        }])
        .unwrap(),
    }];
    let seen_order = std::cell::RefCell::new(Vec::new());
    let proc_cb = |cid: u16, _cur: Option<&[u8]>, ops: &[&AppDataUpdateOp]| {
        seen_order.borrow_mut().push(cid);
        match ops.last() {
            Some(AppDataUpdateOp::Update(d)) => Ok(Some(d.clone())),
            _ => Ok(None),
        }
    };
    apply_app_data_updates_with_processor(
        &order_gc,
        &[
            (0x3002, AppDataUpdateOp::Update(vec![2])),
            (0x3001, AppDataUpdateOp::Update(vec![1])),
        ],
        Some(&proc_cb),
    )
    .unwrap();
    assert_eq!(*seen_order.borrow(), vec![0x3002, 0x3001]);

    // ProposalQueue byte accounting across add, drop_by_ref, clear_pending, and direct in-place
    // replacement of `pub pending[0]` without changing `pending.len()`!
    let mut q = ProposalQueue::new();
    let chunk_size = 5 * 1024 * 1024; // 5 MiB each: 4 fit (20 MiB <= 24 MiB), 5th exceeds 24 MiB!
    let make_item = |id: u8, size: usize| PendingProposal {
        reference: vec![id; 32],
        sender: Sender::Member(id as u32),
        proposal: Proposal::AppEphemeral {
            component_id: 0x1001,
            data: vec![id; size],
        },
    };
    for id in 0..4u8 {
        q.add(make_item(id, chunk_size)).unwrap();
    }
    assert_eq!(q.add(make_item(4, chunk_size)).err(), Some(Error::LimitExceeded));

    // Drop one item -> 15 MiB -> adding a 5 MiB item succeeds again!
    assert!(q.drop_by_ref(&[1u8; 32]));
    q.add(make_item(4, chunk_size)).unwrap();
    assert_eq!(q.add(make_item(5, chunk_size)).err(), Some(Error::LimitExceeded));

    // Direct in-place replacement of pub `pending[0]` with a 20 MiB item (queue len stays 1):
    // subsequent `add` of a 5 MiB item MUST detect 25 MiB > MAX_PENDING_BYTES!
    q.clear_pending();
    q.add(make_item(10, 1024)).unwrap();
    q.pending[0] = make_item(10, 20 * 1024 * 1024);
    assert_eq!(
        q.add(make_item(11, chunk_size)).err(),
        Some(Error::LimitExceeded)
    );
    assert!(MAX_PENDING_BYTES >= 4 * chunk_size);
}

#[test]
fn audit_4model_v1_to_v11_rustcrypto() {
    for suite in [
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
        CipherSuite::Mls128XwingAes128GcmSha256Ed25519,
        CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44,
    ] {
        run_v1_empty_safe_aad_semantics::<RustCryptoProvider>(suite);
        run_v5_unmerged_leaves_subtree_check::<RustCryptoProvider>(suite);
        run_v7_select_fallback_correctness_and_speed::<RustCryptoProvider>(suite);
        run_v8_psk_cap_and_dedup::<RustCryptoProvider>(suite);
    }
    run_v2_group_context_extensions_size_cap::<RustCryptoProvider>(
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
    );
    run_v3_v4_oversized_outbound_atomicity::<RustCryptoProvider>(
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
    );
    run_v6_v9_large_dictionary_zero_copy::<RustCryptoProvider>(
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
    );
    run_v10_stack_budget_0x0020::<RustCryptoProvider>();
    run_v11_app_updates_cap_and_queue_accounting();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn audit_4model_v1_to_v11_libcrux_pq() {
    for suite in [
        CipherSuite::Mls128XwingAes128GcmSha256Ed25519,
        CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44,
    ] {
        run_v1_empty_safe_aad_semantics::<LibcruxPqProvider>(suite);
        run_v5_unmerged_leaves_subtree_check::<LibcruxPqProvider>(suite);
        run_v7_select_fallback_correctness_and_speed::<LibcruxPqProvider>(suite);
        run_v8_psk_cap_and_dedup::<LibcruxPqProvider>(suite);
    }
    run_v2_group_context_extensions_size_cap::<LibcruxPqProvider>(
        CipherSuite::Mls128XwingAes128GcmSha256Ed25519,
    );
    run_v3_v4_oversized_outbound_atomicity::<LibcruxPqProvider>(
        CipherSuite::Mls128XwingAes128GcmSha256Ed25519,
    );
    run_v6_v9_large_dictionary_zero_copy::<LibcruxPqProvider>(
        CipherSuite::Mls128XwingAes128GcmSha256Ed25519,
    );
    run_v10_stack_budget_0x0020::<LibcruxPqProvider>();
}
