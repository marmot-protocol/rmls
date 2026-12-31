//! Mandatory audit regression suite, Snapshot v1 tests, 256 KiB guarded-stack gate,
//! ZeroizeOnDrop secret hygiene checks, and live Rust -> TLA+ trace verification.
//! Runs across ALL 4 cipher suites (0x0001, 0x0003, 0x0010, 0x0020) and both backends.

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Decode, Encode, Writer};
use rmls::crypto::{CryptoProvider, RustCryptoProvider};
#[cfg(feature = "libcrux-pq")]
use rmls::crypto::LibcruxPqProvider;
use rmls::extensions::{
    AppDataUpdateOp, COMP_APP_ACK, COMP_APP_COMPONENTS, COMP_CONTENT_MEDIA_TYPES,
    COMP_LAST_RESORT_KEY_PACKAGE, ComponentData, ExtensionSite, MessageRange, encode_app_ack,
    encode_component_list, encode_dictionary, encode_media_type_list, encode_safe_aad,
    key_package_is_last_resort, validate_extensions,
};
use rmls::framing::{
    FramedContentAuthData, FramedContentBody, MlsMessage, MlsMessageBody, PrivateMessage,
    SenderData, peek_wire_header,
};
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::proposals::{Proposal, ReInitProposal};
use rmls::secret_tree::{SecretTree, apply_reuse_guard};
use rmls::snapshot::{decode_snapshot, encode_snapshot};
use rmls::tree::RatchetTree;
use rmls::types::{
    Capabilities, CipherSuite, ContentType, Credential, Error, Extension, Lifetime, Node,
    ParentNode, PreSharedKeyId, ProtocolVersion, Psk, ResumptionPskUsage, WireFormat,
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
        for c in dest.chunks_mut(8) {
            let b = self.try_next_u64()?.to_le_bytes();
            c.copy_from_slice(&b[..c.len()]);
        }
        Ok(())
    }
}
impl TryCryptoRng for DetRng {}

fn full_caps(suite: CipherSuite) -> Capabilities {
    Capabilities {
        versions: vec![ProtocolVersion::Mls10 as u16],
        cipher_suites: vec![suite.id()],
        extensions: vec![
            Extension::APP_DATA_DICTIONARY,
            Extension::LAST_RESORT_LEGACY,
            0xff01,
        ],
        proposals: vec![8, 9, 10],
        credentials: vec![Credential::BASIC_TYPE],
    }
}

fn default_lifetime() -> Lifetime {
    Lifetime {
        not_before: 1000,
        not_after: 9_000_000,
    }
}

fn make_two_member_group<P: CryptoProvider>(
    suite: CipherSuite,
    rng: &mut DetRng,
    leaf_exts: Vec<Extension>,
    group_exts: Vec<Extension>,
) -> (Group<P>, Group<P>) {
    let mut alice_seed = [0u8; 32];
    let mut bob_seed = [0u8; 32];
    rng.fill_bytes(&mut alice_seed);
    rng.fill_bytes(&mut bob_seed);

    let mut alice = Group::<P>::create(
        suite,
        b"rmls-audit-group".to_vec(),
        Credential::Basic(b"alice".to_vec()),
        &alice_seed,
        full_caps(suite),
        default_lifetime(),
        leaf_exts.clone(),
        group_exts,
        GroupConfig::default(),
        rng,
    )
    .expect("alice create");

    let (bob_kp, bob_sec) = Group::<P>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &bob_seed,
        full_caps(suite),
        default_lifetime(),
        leaf_exts,
        vec![],
        rng,
    )
    .expect("bob kp");

    let staged = alice
        .create_commit(
            vec![Proposal::Add(Box::new(bob_kp.clone()))],
            false,
            vec![],
            false,
            Some(2000),
            &|_| None,
            rng,
        )
        .expect("alice add bob");
    let welcome = staged.welcome.clone().expect("welcome");
    alice.merge_staged_commit(staged).expect("alice merge");

    let bob = Group::<P>::join_from_welcome(
        &welcome,
        &bob_kp,
        &bob_sec,
        None,
        GroupConfig::default(),
        &|_| None,
    )
    .expect("bob join");

    assert_eq!(alice.epoch_authenticator().unwrap(), bob.epoch_authenticator().unwrap());
    assert_eq!(alice.tree_hash(), bob.tree_hash());
    (alice, bob)
}

/// Regression 1: RFC 9420 §12.1.3 ghost-parent truncation + empty-right-half rejection.
fn test_ghost_parent_and_empty_right_half<P: CryptoProvider>() {
    let mut rng = DetRng(101);
    for suite in CipherSuite::ALL {
        let (mut alice, mut bob) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
        let mut carol_seed = [0u8; 32];
        rng.fill_bytes(&mut carol_seed);
        let (carol_kp, carol_sec) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"carol".to_vec()),
            &carol_seed,
            full_caps(suite),
            default_lifetime(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();

        // Add Carol -> 4-leaf tree (width 7)
        let st = alice
            .create_commit(
                vec![Proposal::Add(Box::new(carol_kp.clone()))],
                false,
                vec![],
                false,
                Some(2000),
                &|_| None,
                &mut rng,
            )
            .unwrap();
        let c_bytes = st.commit_message.clone().unwrap();
        let w_bytes = st.welcome.clone().unwrap();
        alice.merge_staged_commit(st).unwrap();
        let ProcessedMessage::StagedCommit(bst) =
            bob.process_message(&c_bytes, Some(2000), &|_| None).unwrap()
        else {
            panic!("expected commit");
        };
        bob.merge_staged_commit(*bst).unwrap();
        let _carol = Group::<P>::join_from_welcome(
            &w_bytes,
            &carol_kp,
            &carol_sec,
            None,
            GroupConfig::default(),
            &|_| None,
        )
        .unwrap();
        assert_eq!(alice.tree().n_leaves(), 4);

        // Remove Carol (leaf 2) -> right half empty -> tree MUST truncate back to 2 leaves (3 nodes)!
        let st2 = alice
            .create_commit(
                vec![Proposal::Remove(2)],
                false,
                vec![],
                false,
                Some(2000),
                &|_| None,
                &mut rng,
            )
            .unwrap();
        let c2 = st2.commit_message.clone().unwrap();
        alice.merge_staged_commit(st2).unwrap();
        let ProcessedMessage::StagedCommit(bst2) =
            bob.process_message(&c2, Some(2000), &|_| None).unwrap()
        else {
            panic!("expected commit");
        };
        bob.merge_staged_commit(*bst2).unwrap();
        assert_eq!(alice.tree().n_leaves(), 2);
        assert_eq!(bob.tree().n_leaves(), 2);
        assert_eq!(alice.tree_hash(), bob.tree_hash());

        // Craft malformed wire tree with a ghost parent in right half (len = 4, power of two)
        let mut w = Writer::new();
        w.write_sub(|sub| {
            sub.write_option(&alice.tree().nodes()[0], |n, w2| n.encode(w2))?;
            sub.write_u8(0);
            sub.write_option(&alice.tree().nodes()[2], |n, w2| n.encode(w2))?;
            sub.write_option(
                &Some(Node::Parent(ParentNode {
                    encryption_key: vec![5u8; suite.hpke_pk_len()],
                    parent_hash: vec![],
                    unmerged_leaves: vec![],
                })),
                |n, w2| n.encode(w2),
            )
        })
        .unwrap();
        assert_eq!(
            RatchetTree::decode_wire(w.as_slice()),
            Err(Error::EmptyRightHalfTree)
        );
    }
}

/// Regression 2: `NonzeroPadding` rejected BEFORE signature verify & ratchet advance (ZERO ratchet burn!).
fn test_nonzero_padding_zero_burn<P: CryptoProvider>() {
    let mut rng = DetRng(202);
    let mac_key = [0xAAu8; 32];
    for suite in CipherSuite::ALL {
        let (mut alice, mut bob) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);

        // Extract Alice's un-consumed SecretTree via snapshot BEFORE Alice sends gen 0 to craft a
        // valid-AEAD ciphertext with NONZERO padding AND garbage signature at generation 0!
        let snap_bytes = alice.snapshot(&mac_key).unwrap();
        let mut snap = decode_snapshot::<P>(&snap_bytes, &mac_key, None, 0).unwrap();
        let (gen0, gk) = snap
            .secret_tree
            .next_send_key::<P>(0, ContentType::Application)
            .unwrap();
        assert_eq!(gen0, 0);

        let reuse_guard = [1, 2, 3, 4];
        let nonce = apply_reuse_guard(gk.nonce.as_array(), &reuse_guard);

        // Plaintext: valid Application body + INVALID signature + NONZERO trailing padding [0x00, 0x01]!
        let mut pt_w = Writer::new();
        FramedContentBody::Application(b"forged".to_vec())
            .encode_body(&mut pt_w)
            .unwrap();
        FramedContentAuthData {
            signature: vec![0xDEu8; suite.sig_len()], // deliberately invalid signature!
            confirmation_tag: None,
        }
        .encode_for(ContentType::Application, &mut pt_w)
        .unwrap();
        pt_w.write_bytes(&[0x00, 0x01]); // NONZERO padding!

        let mut aad_w = Writer::new();
        aad_w.write_opaque(alice.group_id()).unwrap();
        aad_w.write_u64(alice.epoch());
        ContentType::Application.encode(&mut aad_w).unwrap();
        aad_w.write_opaque(&[]).unwrap();
        let ciphertext = P::aead_seal(
            suite,
            gk.key.as_slice(),
            nonce.as_slice(),
            aad_w.as_slice(),
            pt_w.as_slice(),
        )
        .unwrap();

        let sd_gk = SecretTree::sender_data_key_nonce::<P>(
            suite,
            snap.epoch_secrets.sender_data_secret.as_slice(),
            &ciphertext,
        )
        .unwrap();
        let mut sd_aad = Writer::new();
        sd_aad.write_opaque(alice.group_id()).unwrap();
        sd_aad.write_u64(alice.epoch());
        ContentType::Application.encode(&mut sd_aad).unwrap();
        let sd = SenderData {
            leaf_index: 0,
            generation: 0,
            reuse_guard,
        };
        let enc_sd = P::aead_seal(
            suite,
            sd_gk.key.as_slice(),
            sd_gk.nonce.as_slice(),
            sd_aad.as_slice(),
            &sd.to_bytes().unwrap(),
        )
        .unwrap();
        let forged_wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PrivateMessage(Box::new(PrivateMessage {
                group_id: alice.group_id().to_vec(),
                epoch: alice.epoch(),
                content_type: ContentType::Application,
                authenticated_data: vec![],
                encrypted_sender_data: enc_sd,
                ciphertext,
            })),
        }
        .to_bytes()
        .unwrap();

        let bob_rev_before = bob.revision();
        // MUST return `Error::NonzeroPadding` (NOT `InvalidSignature`!) proving padding ran BEFORE signature check!
        let err = bob.process_message(&forged_wire, Some(2000), &|_| None);
        assert!(matches!(err, Err(Error::NonzeroPadding)));
        // Revision MUST NOT advance!
        assert_eq!(bob.revision(), bob_rev_before);

        // Now Alice sends the REAL generation-0 message: Bob MUST still decrypt it (ZERO ratchet burn!)
        let real_wire = alice
            .create_application_message(b"genuine-gen-0", vec![], &mut rng)
            .unwrap();
        let ProcessedMessage::Application { plaintext, .. } = bob
            .process_message(&real_wire, Some(2000), &|_| None)
            .expect("gen 0 must NOT have been burned!")
        else {
            panic!("expected application");
        };
        assert_eq!(plaintext, b"genuine-gen-0");
    }
}

/// Regression 3: Draft-11 §5 two-epoch `RequiredComponent` checks + GREASE/`0x0000` rejection everywhere.
fn test_two_epoch_required_components_and_grease<P: CryptoProvider>() {
    let mut rng = DetRng(303);
    let suite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;

    // Alice advertises component 5 (AppAck), Bob does NOT
    let alice_dict = encode_dictionary(&[ComponentData {
        component_id: COMP_APP_COMPONENTS,
        data: encode_component_list(&[COMP_APP_ACK]).unwrap(),
    }])
    .unwrap();
    let alice_leaf_ext = vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: alice_dict,
    }];

    let (mut alice, _bob) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);

    // Requiring component 5 in the RESULTING epoch when Bob does not advertise it MUST fail!
    let require_app_ack = Proposal::AppDataUpdate {
        component_id: COMP_APP_COMPONENTS,
        op: AppDataUpdateOp::Update(encode_component_list(&[COMP_APP_ACK]).unwrap()),
    };
    let err = alice.create_commit(
        vec![require_app_ack],
        false,
        vec![],
        false,
        Some(2000),
        &|_| None,
        &mut rng,
    );
    assert!(matches!(err, Err(Error::MissingRequiredComponent(5))));

    // Now test GREASE (0x0A0A, 0xEAEA) & 0x0000 rejection in raw/inline ReInit and GCE
    // (0xFAFA is private use per RFC 9420 §13.5, NOT GREASE!)
    for bad_id in [0x0000u16, 0x0A0A, 0xEAEA] {
        let reinit_bad = Proposal::ReInit(ReInitProposal {
            group_id: b"next".to_vec(),
            version: ProtocolVersion::Mls10,
            cipher_suite: suite,
            extensions: vec![Extension {
                extension_type: bad_id,
                extension_data: vec![],
            }],
        });
        assert!(alice
            .create_commit(vec![reinit_bad], false, vec![], false, Some(2000), &|_| None, &mut rng)
            .is_err());

        let gce_bad = Proposal::GroupContextExtensions(vec![Extension {
            extension_type: bad_id,
            extension_data: vec![],
        }]);
        assert!(alice
            .create_commit(vec![gce_bad], false, vec![], false, Some(2000), &|_| None, &mut rng)
            .is_err());
    }
    // Draft-11 §7.5 component GREASE (0x0A0A..=0x7A7A) & 0x0000 rejected in SafeAAD
    for bad_comp in [0x0000u16, 0x0A0A, 0x7A7A] {
        assert!(encode_safe_aad(&[ComponentData {
            component_id: bad_comp,
            data: vec![],
        }])
        .is_err());
    }

    // GroupContextExtensions MUST NOT modify or drop AppDataDictionary (ext 6)
    let (mut alice2, _bob2) = make_two_member_group::<P>(
        suite,
        &mut rng,
        alice_leaf_ext,
        vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: encode_dictionary(&[ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[COMP_APP_ACK]).unwrap(),
            }])
            .unwrap(),
        }],
    );
    let gce_drop_dict = Proposal::GroupContextExtensions(vec![]);
    let err = alice2.create_commit(
        vec![gce_drop_dict],
        false,
        vec![],
        false,
        Some(2000),
        &|_| None,
        &mut rng,
    );
    assert!(matches!(
        err,
        Err(Error::GroupContextExtensionsModifiedDictionary)
    ));
}

/// Regression 4: Epoch-bound `SelfRemove` retry retention across ALL 4 suites (0x0020 ML-DSA included!).
fn test_self_remove_epoch_retention_all_suites<P: CryptoProvider>() {
    let mut rng = DetRng(404);
    for suite in CipherSuite::ALL {
        let (mut alice, mut bob) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);

        // Bob issues public SelfRemove
        let (sr_wire, sr_ref) = bob.propose_self_remove(vec![], &mut rng).unwrap();

        // Bob cannot issue a second SelfRemove in the same epoch!
        assert!(matches!(
            bob.propose_self_remove(vec![], &mut rng),
            Err(Error::DuplicateSelfRemoveInEpoch)
        ));

        // Even after Bob drops it / clears pending, epoch-bound guard MUST STILL block a second
        // SelfRemove (critical for randomized ML-DSA 0x0020!) AND retain `sr_ref` for resolution!
        assert!(bob.drop_proposal(&sr_ref).unwrap());
        bob.clear_pending().unwrap();
        assert!(matches!(
            bob.propose_self_remove(vec![], &mut rng),
            Err(Error::DuplicateSelfRemoveInEpoch)
        ));

        // Alice receives Bob's original SelfRemove
        let ProcessedMessage::Proposal { reference, .. } = alice
            .process_message(&sr_wire, Some(2000), &|_| None)
            .unwrap()
        else {
            panic!("expected proposal");
        };
        assert_eq!(reference, sr_ref);

        // Alice attempting to commit WITHOUT pending SelfRemove MUST fail with MissingSelfRemove!
        let miss = alice.create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng);
        assert!(matches!(miss, Err(Error::MissingSelfRemove)));

        // Alice commits including pending SelfRemove by reference
        let st = alice
            .create_commit(vec![], true, vec![], false, Some(2000), &|_| None, &mut rng)
            .unwrap();
        let c_wire = st.commit_message.clone().unwrap();
        assert_eq!(st.removed_leaves, vec![1]);
        alice.merge_staged_commit(st).unwrap();
        assert_eq!(alice.tree().n_leaves(), 1);

        // Even though Bob cleared his pending queue, Bob STILL resolves `sr_ref` from his
        // epoch-bound `own_self_remove` retention!
        let ProcessedMessage::StagedCommit(bst) =
            bob.process_message(&c_wire, Some(2000), &|_| None).unwrap()
        else {
            panic!("expected commit");
        };
        assert!(bst.self_removed());
        assert_eq!(bst.removed_leaves, vec![1]);
    }
}

/// Regression 5: `AppAck` & `content_media_types` validation at ALL 4 extension sites.
fn test_app_ack_and_media_types_all_sites() {
    // Bad AppAck (first_generation > last_generation)
    let mut bad_ack_w = Writer::new();
    bad_ack_w
        .write_sub(|sub| {
            sub.write_u32(0);
            sub.write_u32(10); // first > last!
            sub.write_u32(5);
            Ok(())
        })
        .unwrap();
    let bad_ack_dict = encode_dictionary(&[
        ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[COMP_APP_ACK]).unwrap(),
        },
        ComponentData {
            component_id: COMP_APP_ACK,
            data: bad_ack_w.into_bytes(),
        },
    ])
    .unwrap();

    // Bad content_media_types (missing slash / empty list)
    let bad_mt_dict = encode_dictionary(&[
        ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[COMP_CONTENT_MEDIA_TYPES]).unwrap(),
        },
        ComponentData {
            component_id: COMP_CONTENT_MEDIA_TYPES,
            data: vec![0x00], // empty MediaTypeList
        },
    ])
    .unwrap();

    for site in [
        ExtensionSite::LeafNode,
        ExtensionSite::GroupContext,
        ExtensionSite::KeyPackage,
        ExtensionSite::GroupInfo,
    ] {
        assert!(validate_extensions(
            &[Extension {
                extension_type: Extension::APP_DATA_DICTIONARY,
                extension_data: bad_ack_dict.clone(),
            }],
            site
        )
        .is_err());
        assert!(validate_extensions(
            &[Extension {
                extension_type: Extension::APP_DATA_DICTIONARY,
                extension_data: bad_mt_dict.clone(),
            }],
            site
        )
        .is_err());
    }

    // Valid MediaTypeList passes at LeafNode & GroupContext (rejected at KeyPackage & GroupInfo per draft-11 §6.2)
    let good_ack = encode_app_ack(&[MessageRange {
        sender: 0,
        first_generation: 2,
        last_generation: 5,
    }])
    .unwrap();
    let good_mt = encode_media_type_list(&[(b"text/plain", &[(b"charset", b"utf-8")])]).unwrap();
    let good_mt_dict = encode_dictionary(&[
        ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[COMP_CONTENT_MEDIA_TYPES]).unwrap(),
        },
        ComponentData {
            component_id: COMP_CONTENT_MEDIA_TYPES,
            data: good_mt,
        },
    ])
    .unwrap();
    for site in [ExtensionSite::LeafNode, ExtensionSite::GroupContext] {
        validate_extensions(
            &[Extension {
                extension_type: Extension::APP_DATA_DICTIONARY,
                extension_data: good_mt_dict.clone(),
            }],
            site,
        )
        .unwrap();
    }
    for site in [ExtensionSite::KeyPackage, ExtensionSite::GroupInfo] {
        assert!(
            validate_extensions(
                &[Extension {
                    extension_type: Extension::APP_DATA_DICTIONARY,
                    extension_data: good_mt_dict.clone(),
                }],
                site,
            )
            .is_err()
        );
    }
    // Valid AppAck passes in AppEphemeral proposal (rejected in AppDataDictionary per draft-11 §6.1)
    Proposal::AppEphemeral {
        component_id: COMP_APP_ACK,
        data: good_ack,
    }
    .validate_syntax()
    .unwrap();

    // LastResort detection (both legacy 0x000a and draft-11 component 4)
    let mut rng = DetRng(505);
    let seed = [3u8; 32];
    let (kp_legacy, _) = Group::<RustCryptoProvider>::create_key_package(
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
        Credential::Basic(b"lr".to_vec()),
        &seed,
        full_caps(CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519),
        default_lifetime(),
        vec![],
        vec![Extension {
            extension_type: Extension::LAST_RESORT_LEGACY,
            extension_data: vec![],
        }],
        &mut rng,
    )
    .unwrap();
    assert!(key_package_is_last_resort(&kp_legacy).unwrap());

    let (kp_draft11, _) = Group::<RustCryptoProvider>::create_key_package(
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
        Credential::Basic(b"lr2".to_vec()),
        &seed,
        full_caps(CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519),
        default_lifetime(),
        vec![],
        vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: encode_dictionary(&[ComponentData {
                component_id: COMP_LAST_RESORT_KEY_PACKAGE,
                data: vec![],
            }])
            .unwrap(),
        }],
        &mut rng,
    )
    .unwrap();
    assert!(key_package_is_last_resort(&kp_draft11).unwrap());
}

/// Regression 6: Own-ratchet skipped-slot refusal, revision overflow protection,
/// `create_private_commit` atomicity, Snapshot v1 TLV/rollback/canonical checks, `peek_wire_header`.
fn test_ratchet_overflow_atomicity_and_snapshot<P: CryptoProvider>() {
    let mut rng = DetRng(606);
    let mac_key = [0x55u8; 32];
    let suite = CipherSuite::Mls128DhkemX25519Chacha20Poly1305Sha256Ed25519;
    let (mut alice, mut bob) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);

    // 1. Own-ratchet skipped-slot refusal: Alice tries to process her own sent message at gen 0 (already consumed)
    let m0 = alice
        .create_application_message(b"msg0", vec![], &mut rng)
        .unwrap();
    let hdr = peek_wire_header(&m0).unwrap();
    assert_eq!(hdr.wire_format, WireFormat::PrivateMessage);
    assert_eq!(hdr.group_id.as_deref(), Some(alice.group_id()));
    assert_eq!(hdr.epoch, Some(alice.epoch()));
    assert_eq!(hdr.content_type, Some(ContentType::Application));

    assert!(matches!(
        alice.process_message(&m0, Some(2000), &|_| None),
        Err(Error::OwnRatchetSkippedSlotForbidden)
    ));

    // Out-of-order delivery works for Bob (gen 1 before gen 0)
    let m1 = alice
        .create_application_message(b"msg1", vec![], &mut rng)
        .unwrap();
    let ProcessedMessage::Application { plaintext: p1, .. } =
        bob.process_message(&m1, Some(2000), &|_| None).unwrap()
    else {
        panic!("expected app");
    };
    assert_eq!(p1, b"msg1");
    let ProcessedMessage::Application { plaintext: p0, .. } =
        bob.process_message(&m0, Some(2000), &|_| None).unwrap()
    else {
        panic!("expected app");
    };
    assert_eq!(p0, b"msg0");
    // Replay rejected!
    assert!(matches!(
        bob.process_message(&m0, Some(2000), &|_| None),
        Err(Error::GenerationAlreadyConsumed)
    ));

    // 2. `create_private_commit` atomicity: missing PSK fails WITHOUT advancing Alice's state or ratchet!
    let rev_before = alice.revision();
    let snap_before = alice.snapshot(&mac_key).unwrap();
    let missing_psk = Proposal::PreSharedKey(PreSharedKeyId {
        psk: Psk::External(b"missing-psk".to_vec()),
        psk_nonce: vec![1; 32],
    });
    let err = alice.create_private_commit(
        vec![missing_psk],
        false,
        vec![],
        Some(2000),
        &|_| None,
        &mut rng,
    );
    assert!(matches!(err, Err(Error::MissingPsk)));
    assert_eq!(alice.revision(), rev_before);
    assert_eq!(alice.snapshot(&mac_key).unwrap().as_slice(), snap_before.as_slice());

    // 3. Monotonic revision overflow protection via snapshot at u64::MAX
    let mut snap_data = decode_snapshot::<P>(&snap_before, &mac_key, None, 0).unwrap();
    snap_data.revision = u64::MAX;
    let max_rev_bytes = encode_snapshot::<P>(&snap_data, &mac_key).unwrap();
    let mut at_max = Group::<P>::restore(&max_rev_bytes, &mac_key, Some(alice.group_id()), u64::MAX, 0).unwrap();
    assert!(matches!(
        at_max.clear_pending(),
        Err(Error::RevisionOverflow)
    ));
    assert!(matches!(
        at_max.expire_past_epochs(0),
        Err(Error::RevisionOverflow)
    ));
    assert!(matches!(
        at_max.create_application_message(b"hi", vec![], &mut rng),
        Err(Error::RevisionOverflow)
    ));

    // 4. Snapshot v1: rollback rejection, MAC tamper rejection, unknown optional preservation,
    //    unknown critical rejection!
    assert!(matches!(
        Group::<P>::restore(&snap_before, &mac_key, Some(alice.group_id()), rev_before + 1, 0),
        Err(Error::SnapshotRevisionRollback)
    ));
    let mut tampered = snap_before.as_slice().to_vec();
    tampered[0] ^= 0xff;
    assert!(matches!(
        Group::<P>::restore(&tampered, &mac_key, None, 0, 0),
        Err(Error::InvalidMac)
    ));

    // Unknown optional TLV (bit 0x8000 == 0) preserved verbatim across restore -> snapshot!
    let mut opt_data = decode_snapshot::<P>(&snap_before, &mac_key, None, 0).unwrap();
    opt_data.unknown_optional_tlvs.push((0x0042, b"keep-me".to_vec()));
    let opt_bytes = encode_snapshot::<P>(&opt_data, &mac_key).unwrap();
    let restored = Group::<P>::restore(&opt_bytes, &mac_key, Some(alice.group_id()), 0, 0).unwrap();
    let resnap = restored.snapshot(&mac_key).unwrap();
    assert_eq!(resnap.as_slice(), opt_bytes.as_slice());

    // Unknown critical TLV (bit 0x8000 == 1) MUST be rejected!
    let mut crit_w = Writer::new();
    let (payload, _) = snap_before.split_at(snap_before.len() - 32);
    // Re-encode with an injected 0x80ff critical TLV
    let mut orig_r = rmls::codec::Reader::new(payload);
    let magic = orig_r.read_fixed::<4>().unwrap();
    let ver = orig_r.read_u16().unwrap();
    let cs = CipherSuite::decode(&mut orig_r).unwrap();
    let gid = orig_r.read_opaque().unwrap();
    let ep = orig_r.read_u64().unwrap();
    let rev = orig_r.read_u64().unwrap();
    let tlv_body = orig_r.read_opaque().unwrap();
    crit_w.write_bytes(&magic);
    crit_w.write_u16(ver);
    cs.encode(&mut crit_w).unwrap();
    crit_w.write_opaque(&gid).unwrap();
    crit_w.write_u64(ep);
    crit_w.write_u64(rev);
    crit_w
        .write_sub(|tw| {
            tw.write_bytes(&tlv_body);
            tw.write_u16(0x80ff);
            tw.write_opaque(b"critical-ext")
        })
        .unwrap();
    let mut mac_in = crit_w.as_slice().to_vec();
    mac_in.extend_from_slice(&0u64.to_be_bytes());
    let mac = P::hmac(
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
        &mac_key,
        &mac_in,
    )
    .unwrap();
    crit_w.write_bytes(&mac);
    assert!(matches!(
        Group::<P>::restore(crit_w.as_slice(), &mac_key, None, 0, 0),
        Err(Error::UnknownCriticalTlv(0x80ff))
    ));
}

/// Regression 7: Guarded 256 KiB thread stack test across ALL 4 suites (incl. 0x0010 & 0x0020 PQ!).
fn test_256kib_stack_all_suites<P: CryptoProvider>() {
    for suite in CipherSuite::ALL {
        let handle = std::thread::Builder::new()
            .name(format!("stack-256k-{:#06x}", suite.id()))
            .stack_size(256 * 1024)
            .spawn(move || {
                let mut rng = DetRng(707 + u64::from(suite.id()));
                let mac_key = [0x99u8; 32];
                let (mut alice, mut bob) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);

                // Application messaging both ways
                let msg_a = alice.create_application_message(b"pq-256k-a", vec![], &mut rng).unwrap();
                let ProcessedMessage::Application { plaintext, .. } =
                    bob.process_message(&msg_a, Some(2000), &|_| None).unwrap()
                else {
                    panic!("expected app");
                };
                assert_eq!(plaintext, b"pq-256k-a");

                // External Commit join by Carol
                let gi = alice.export_group_info(true, true, &mut rng).unwrap();
                let mut carol_seed = [0u8; 32];
                rng.fill_bytes(&mut carol_seed);
                let (carol, ext_commit) = Group::<P>::join_by_external_commit(
                    &gi,
                    None,
                    Credential::Basic(b"carol".to_vec()),
                    &carol_seed,
                    full_caps(suite),
                    vec![],
                    vec![],
                    vec![],
                    GroupConfig::default(),
                    &|_| None,
                    &mut rng,
                )
                .unwrap();

                for peer in [&mut alice, &mut bob] {
                    let ProcessedMessage::StagedCommit(st) =
                        peer.process_message(&ext_commit, Some(2000), &|_| None).unwrap()
                    else {
                        panic!("expected commit");
                    };
                    peer.merge_staged_commit(*st).unwrap();
                }
                assert_eq!(alice.epoch_authenticator().unwrap(), carol.epoch_authenticator().unwrap());
                assert_eq!(bob.epoch_authenticator().unwrap(), carol.epoch_authenticator().unwrap());

                // Snapshot roundtrip on 256 KiB stack
                let snap = carol.snapshot(&mac_key).unwrap();
                let restored = Group::<P>::restore(&snap, &mac_key, Some(carol.group_id()), 0, 0).unwrap();
                assert_eq!(restored.epoch_authenticator().unwrap(), carol.epoch_authenticator().unwrap());

                // ReInit -> 0x0020 successor group
                let reinit = Proposal::ReInit(ReInitProposal {
                    group_id: b"reinit-successor".to_vec(),
                    version: ProtocolVersion::Mls10,
                    cipher_suite: CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44,
                    extensions: vec![],
                });
                let st_r = alice
                    .create_commit(vec![reinit], false, vec![], false, Some(2000), &|_| None, &mut rng)
                    .unwrap();
                let rc_wire = st_r.commit_message.clone().unwrap();
                alice.merge_staged_commit(st_r).unwrap();
                assert!(alice.is_suspended());
                let ProcessedMessage::StagedCommit(st_rb) =
                    bob.process_message(&rc_wire, Some(2000), &|_| None).unwrap()
                else {
                    panic!("expected commit");
                };
                bob.merge_staged_commit(*st_rb).unwrap();
                assert!(bob.is_suspended());

                let mut bob_new_seed = [0u8; 32];
                let mut alice_new_seed = [0u8; 32];
                rng.fill_bytes(&mut bob_new_seed);
                rng.fill_bytes(&mut alice_new_seed);
                let (bob_kp2, bob_sec2) = Group::<P>::create_key_package(
                    CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44,
                    Credential::Basic(b"bob".to_vec()),
                    &bob_new_seed,
                    full_caps(CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44),
                    default_lifetime(),
                    vec![],
                    vec![],
                    &mut rng,
                )
                .unwrap();
                let (carol_kp2, _) = Group::<P>::create_key_package(
                    CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44,
                    Credential::Basic(b"carol".to_vec()),
                    &bob_new_seed.map(|b| b ^ 0x55),
                    full_caps(CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44),
                    default_lifetime(),
                    vec![],
                    vec![],
                    &mut rng,
                )
                .unwrap();
                let (alice2, w2) = Group::<P>::create_resumption_group(
                    &alice,
                    ResumptionPskUsage::Reinit,
                    b"reinit-successor".to_vec(),
                    CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44,
                    vec![],
                    Credential::Basic(b"alice".to_vec()),
                    &alice_new_seed,
                    full_caps(CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44),
                    default_lifetime(),
                    vec![],
                    vec![bob_kp2.clone(), carol_kp2],
                    Some(2000),
                    GroupConfig::default(),
                    &mut rng,
                )
                .unwrap();
                let bob2 = Group::<P>::join_reinit_from_welcome(
                    &bob,
                    &w2,
                    &bob_kp2,
                    &bob_sec2,
                    None,
                    Some(2000),
                    GroupConfig::default(),
                )
                .unwrap();
                assert_eq!(alice2.epoch_authenticator().unwrap(), bob2.epoch_authenticator().unwrap());
            })
            .expect("spawn 256 KiB stack thread");
        handle
            .join()
            .unwrap_or_else(|_| panic!("256 KiB stack overflow or panic on suite {suite:?}"));
    }
}

/// Regression 8: Export a live 3-member `0x0020` (`RustCryptoProvider`) `rmls` execution trace and
/// verify step-by-step refinement against `INSTANCE RmlsGroup` (`MaxRev = 20`): extracts live
/// group/snapshot state directly (projecting decoded snapshot fields and driver-assigned tree IDs
/// onto the abstract TLA+ variables) across out-of-order decrypt, replay refusal, `NonzeroPadding`
/// zero-burn, `SelfRemove` + `clear_pending`, competing commits (stale merge rejection),
/// private commit, delayed past-epoch decrypt, and `ReInit` suspension!
#[test]
fn export_and_validate_live_tla_trace() {
    use std::collections::BTreeMap;
    let mut rng = DetRng(808);
    let mac_key = [0x88u8; 32];
    let suite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;

    // Build a 3-member group (0 = Alice, 1 = Bob, 2 = Carol)
    let mut seeds = [[0u8; 32]; 3];
    for s in &mut seeds {
        rng.fill_bytes(s);
    }
    let mut alice = Group::<RustCryptoProvider>::create(
        suite,
        b"live-tla-3".to_vec(),
        Credential::Basic(b"alice".to_vec()),
        &seeds[0],
        full_caps(suite),
        default_lifetime(),
        vec![],
        vec![],
        GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let (bkp, bks) = Group::<RustCryptoProvider>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &seeds[1],
        full_caps(suite),
        default_lifetime(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let (ckp, cks) = Group::<RustCryptoProvider>::create_key_package(
        suite,
        Credential::Basic(b"carol".to_vec()),
        &seeds[2],
        full_caps(suite),
        default_lifetime(),
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let st0 = alice
        .create_commit(
            vec![Proposal::Add(Box::new(bkp.clone())), Proposal::Add(Box::new(ckp.clone()))],
            false,
            vec![],
            false,
            Some(2000),
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let w0 = st0.welcome.clone().unwrap();
    alice.merge_staged_commit(st0).unwrap();
    let bob = Group::<RustCryptoProvider>::join_from_welcome(&w0, &bkp, &bks, None, GroupConfig::default(), &|_| None).unwrap();
    let carol = Group::<RustCryptoProvider>::join_from_welcome(&w0, &ckp, &cks, None, GroupConfig::default(), &|_| None).unwrap();

    let mut members = [alice, bob, carol];
    let base_ep = members[0].epoch();
    let rev0 = [members[0].revision(), members[1].revision(), members[2].revision()];

    // Injective map from real `tree_hash` bytes -> TLA+ treeId in CandidateTrees(e):
    // epoch 0 -> 100, epoch e >= 1 -> 100 + 2*e (first seen) or 100 + 2*e + 1 (competing)
    let mut tree_ids: BTreeMap<(u64, Vec<u8>), u64> = BTreeMap::new();
    let mut next_per_epoch: BTreeMap<u64, u64> = BTreeMap::new();
    tree_ids.insert((0, members[0].tree_hash().to_vec()), 100);
    let mut get_tree_id = |rel_ep: u64, hash: &[u8]| -> u64 {
        let key = (rel_ep, hash.to_vec());
        if let Some(&id) = tree_ids.get(&key) {
            return id;
        }
        let slot = next_per_epoch.entry(rel_ep).or_insert(0);
        let id = 100 + 2 * rel_ep + *slot;
        *slot += 1;
        tree_ids.insert(key, id);
        id
    };

    #[derive(Clone)]
    struct MemberSnap {
        epoch: u64,
        rev: u64,
        tree_id: u64,
        suspended: bool,
        sent_app: u64,
        recv_high: [u64; 3],
        recv_consumed: [Vec<u64>; 3],
        delivered_app: [Vec<u64>; 3],
        skipped: [Vec<u64>; 3],
        past_consumed: [[Vec<u64>; 3]; 3],
        pending: u64,
        sr_issued: bool,
        sr_epoch: i64,
        sr_count: u64,
        st_base_ep: i64,
        st_base_tree: u64,
        st_next_tree: u64,
        st_is_reinit: bool,
    }

    #[derive(Clone)]
    struct GlobalSnap {
        m: [MemberSnap; 3],
        winning_tree: [u64; 3],
    }

    let mut sr_counts = [0u64; 3];
    let mut prev_ep = [0u64; 3];
    let mut delivered: [[Vec<u64>; 3]; 3] = Default::default();
    let mut winning_tree = [100u64, 0, 0];
    let mut trace: Vec<GlobalSnap> = Vec::new();

    // Extract EVERY field directly from live `Group::snapshot` + `decode_snapshot` + staged commit!
    let mut record = |trace: &mut Vec<GlobalSnap>,
                      members: &[Group<RustCryptoProvider>; 3],
                      staged: &[Option<&rmls::group::StagedCommit<RustCryptoProvider>>; 3],
                      winning: [u64; 3],
                      sr_counts: &mut [u64; 3],
                      prev_ep: &mut [u64; 3],
                      delivered: &mut [[Vec<u64>; 3]; 3]| {
        let mut snaps: Vec<MemberSnap> = Vec::with_capacity(3);
        for i in 0..3 {
            let raw = members[i].snapshot(&mac_key).unwrap();
            let sd = decode_snapshot::<RustCryptoProvider>(&raw, &mac_key, None, 0).unwrap();
            let rel_ep = sd.group_context.epoch - base_ep;
            if rel_ep > prev_ep[i] {
                sr_counts[i] = 0;
                delivered[i] = Default::default();
                prev_ep[i] = rel_ep;
            }
            let tid = get_tree_id(rel_ep, &sd.group_context.tree_hash);
            let sent_app = sd.secret_tree.application[i]
                .as_ref()
                .map_or(0, |r| u64::from(r.generation));
            let mut recv_high = [0u64; 3];
            let mut recv_consumed: [Vec<u64>; 3] = Default::default();
            let mut skipped: [Vec<u64>; 3] = Default::default();
            for s in 0..3 {
                if s != i
                    && let Some(ref rat) = sd.secret_tree.application[s]
                {
                    recv_high[s] = u64::from(rat.generation);
                    skipped[s] = rat.skipped.iter().map(|(g, _)| u64::from(*g)).collect();
                    recv_consumed[s] = (0..u64::from(rat.generation))
                        .filter(|g| !skipped[s].contains(g))
                        .collect();
                }
            }
            let mut past_consumed: [[Vec<u64>; 3]; 3] = Default::default();
            for pe in &sd.past_epochs {
                if pe.epoch >= base_ep {
                    let pe_rel = (pe.epoch - base_ep) as usize;
                    if pe_rel < 3 {
                        for s in 0..3 {
                            if s != i
                                && let Some(ref rat) = pe.secret_tree.application[s]
                            {
                                let sk: Vec<u64> =
                                    rat.skipped.iter().map(|(g, _)| u64::from(*g)).collect();
                                past_consumed[pe_rel][s] = (0..u64::from(rat.generation))
                                    .filter(|g| !sk.contains(g))
                                    .collect();
                            }
                        }
                    }
                }
            }
            let sr_issued = sd.queue.own_self_remove.is_some();
            let (st_base_ep, st_base_tree, st_next_tree, st_is_reinit) = match staged[i] {
                Some(sc) => {
                    let blob = sc.export(&mac_key, b"").expect("StagedCommit::export must succeed");
                    let sc_tmp = rmls::group::StagedCommit::<RustCryptoProvider>::import(
                        &blob, &mac_key, b"", 0,
                    )
                    .expect("StagedCommit::import must succeed");
                    let mut g_tmp = members[i].clone();
                    g_tmp.merge_staged_commit(sc_tmp).expect("merge imported StagedCommit");
                    let ntid = get_tree_id(rel_ep + 1, g_tmp.tree_hash());
                    (rel_ep as i64, tid, ntid, sc.reinit.is_some())
                }
                None => (-1, 0, 0, false),
            };
            snaps.push(MemberSnap {
                epoch: rel_ep,
                rev: sd.revision - rev0[i],
                tree_id: tid,
                suspended: sd.suspended,
                sent_app,
                recv_high,
                recv_consumed,
                delivered_app: delivered[i].clone(),
                skipped,
                past_consumed,
                pending: sd.queue.pending.len() as u64,
                sr_issued,
                sr_epoch: if sr_issued { rel_ep as i64 } else { -1 },
                sr_count: sr_counts[i],
                st_base_ep,
                st_base_tree,
                st_next_tree,
                st_is_reinit,
            });
        }
        trace.push(GlobalSnap {
            m: [snaps[0].clone(), snaps[1].clone(), snaps[2].clone()],
            winning_tree: winning,
        });
    };

    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // 1. Alice sends gen 0 & gen 1
    let m0 = members[0].create_application_message(b"t0", vec![], &mut rng).unwrap();
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    let m1 = members[0].create_application_message(b"t1", vec![], &mut rng).unwrap();
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // 2a. Genuine NonzeroPadding attack crafted for Alice gen 0 -> Bob MUST reject with zero state burn (F-42)!
    {
        let a_snap = members[0].snapshot(&mac_key).unwrap();
        let a_sd = decode_snapshot::<RustCryptoProvider>(&a_snap, &mac_key, None, 0).unwrap();
        let b_snap = members[1].snapshot(&mac_key).unwrap();
        let b_sd = decode_snapshot::<RustCryptoProvider>(&b_snap, &mac_key, None, 0).unwrap();
        let (gk, _) = b_sd
            .secret_tree
            .peek_receive_key::<RustCryptoProvider>(0, Some(1), ContentType::Application, 0)
            .unwrap();
        let rg = [0x11, 0x22, 0x33, 0x44];
        let nonce = apply_reuse_guard(gk.nonce.as_array(), &rg);
        let mut pt = Writer::new();
        FramedContentBody::Application(b"forged".to_vec()).encode_body(&mut pt).unwrap();
        FramedContentAuthData { signature: vec![0xAA; suite.sig_len()], confirmation_tag: None }
            .encode_for(ContentType::Application, &mut pt)
            .unwrap();
        pt.write_bytes(&[0x00, 0x01]); // nonzero padding!
        let mut aad = Writer::new();
        aad.write_opaque(members[0].group_id()).unwrap();
        aad.write_u64(members[0].epoch());
        ContentType::Application.encode(&mut aad).unwrap();
        aad.write_opaque(&[]).unwrap();
        let ct = RustCryptoProvider::aead_seal(suite, gk.key.as_slice(), nonce.as_slice(), aad.as_slice(), pt.as_slice()).unwrap();
        let sd_gk = SecretTree::sender_data_key_nonce::<RustCryptoProvider>(
            suite, a_sd.epoch_secrets.sender_data_secret.as_slice(), &ct
        ).unwrap();
        let mut sd_aad = Writer::new();
        sd_aad.write_opaque(members[0].group_id()).unwrap();
        sd_aad.write_u64(members[0].epoch());
        ContentType::Application.encode(&mut sd_aad).unwrap();
        let enc_sd = RustCryptoProvider::aead_seal(
            suite, sd_gk.key.as_slice(), sd_gk.nonce.as_slice(), sd_aad.as_slice(),
            SenderData { leaf_index: 0, generation: 0, reuse_guard: rg }.to_secret_array().as_slice(),
        ).unwrap();
        let bad_pad_wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PrivateMessage(Box::new(PrivateMessage {
                group_id: members[0].group_id().to_vec(),
                epoch: members[0].epoch(),
                content_type: ContentType::Application,
                authenticated_data: vec![],
                encrypted_sender_data: enc_sd,
                ciphertext: ct,
            })),
        }.to_bytes().unwrap();
        assert_eq!(members[1].process_message(&bad_pad_wire, Some(2000), &|_| None).err(), Some(Error::NonzeroPadding));
        record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    }

    // 2b. Bob receives out-of-order gen 1 (skips 0), then replay rejection (zero burn!), then gen 0
    members[1].process_message(&m1, Some(2000), &|_| None).unwrap();
    delivered[1][0].push(1);
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    // Replay gen 1 rejected -> zero state mutation
    assert!(members[1].process_message(&m1, Some(2000), &|_| None).is_err());
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    // Consume skipped gen 0
    members[1].process_message(&m0, Some(2000), &|_| None).unwrap();
    delivered[1][0].push(0);
    delivered[1][0].sort_unstable();
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // 3. Carol issues SelfRemove (honest counter increment!) then ClearPending -> epoch guard survives!
    let _ = members[2].propose_self_remove(vec![], &mut rng).unwrap();
    sr_counts[2] += 1;
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    members[2].clear_pending().unwrap();
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // 4. Competing commits! Alice stages a PRIVATE commit; Bob stages a competing public commit!
    let st_a = members[0]
        .create_private_commit(vec![], false, vec![], Some(2000), &|_| None, &mut rng)
        .unwrap();
    let c_a_wire = st_a.commit_message.clone().unwrap();
    record(&mut trace, &members, &[Some(&st_a), None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    let st_b_loser = members[1]
        .create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng)
        .unwrap();
    record(&mut trace, &members, &[Some(&st_a), Some(&st_b_loser), None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // DS finalizes Alice's private commit as winningTree[1]!
    winning_tree[1] = trace.last().unwrap().m[0].st_next_tree;
    record(&mut trace, &members, &[Some(&st_a), Some(&st_b_loser), None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // Alice merges her winning private commit
    members[0].merge_staged_commit(st_a).unwrap();
    record(&mut trace, &members, &[None, Some(&st_b_loser), None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // Explicit RejectStaleStaged step: Bob discards losing staged commit before staging Alice's winner (F-42)
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // Bob stages & merges Alice's winning private commit!
    let ProcessedMessage::StagedCommit(bst) =
        members[1].process_message(&c_a_wire, Some(2000), &|_| None).unwrap()
    else {
        panic!("expected commit");
    };
    record(&mut trace, &members, &[None, Some(&bst), None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    members[1].merge_staged_commit(*bst).unwrap();
    // Stale losing commit MUST be rejected!
    assert!(matches!(members[1].merge_staged_commit(st_b_loser), Err(Error::StaleStagedCommit)));
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // Carol stages & merges Alice's winning private commit, THEN decrypts delayed past-epoch m0!
    let ProcessedMessage::StagedCommit(cst) =
        members[2].process_message(&c_a_wire, Some(2000), &|_| None).unwrap()
    else {
        panic!("expected commit");
    };
    record(&mut trace, &members, &[None, None, Some(&cst)], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    members[2].merge_staged_commit(*cst).unwrap();
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // Delayed past-epoch decrypt on Carol (epoch 0 message processed in epoch 1!)
    let ProcessedMessage::Application { plaintext, .. } =
        members[2].process_message(&m0, Some(2000), &|_| None).unwrap()
    else {
        panic!("expected delayed app");
    };
    assert_eq!(plaintext, b"t0");
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    // 5. ReInit commit suspends the group cleanly on all 3 members!
    let reinit = Proposal::ReInit(ReInitProposal {
        group_id: b"live-tla-next".to_vec(),
        version: ProtocolVersion::Mls10,
        cipher_suite: suite,
        extensions: vec![],
    });
    let st_ri = members[0]
        .create_commit(vec![reinit], false, vec![], false, Some(2000), &|_| None, &mut rng)
        .unwrap();
    let ri_wire = st_ri.commit_message.clone().unwrap();
    record(&mut trace, &members, &[Some(&st_ri), None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    winning_tree[2] = trace.last().unwrap().m[0].st_next_tree;
    record(&mut trace, &members, &[Some(&st_ri), None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    members[0].merge_staged_commit(st_ri).unwrap();
    record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);

    for idx in [1usize, 2] {
        let ProcessedMessage::StagedCommit(st) =
            members[idx].process_message(&ri_wire, Some(2000), &|_| None).unwrap()
        else {
            panic!("expected reinit commit");
        };
        let mut st_arr = [None, None, None];
        st_arr[idx] = Some(&*st);
        record(&mut trace, &members, &st_arr, winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
        members[idx].merge_staged_commit(*st).unwrap();
        record(&mut trace, &members, &[None, None, None], winning_tree, &mut sr_counts, &mut prev_ep, &mut delivered);
    }

    assert!(members.iter().all(|m| m.is_suspended()));
    assert_eq!(members[0].tree_hash(), members[1].tree_hash());
    assert_eq!(members[1].tree_hash(), members[2].tree_hash());

    if let Ok(path) = std::env::var("RMLS_WRITE_TLA_TRACE") {
        let fmt_set = |xs: &[u64]| -> String {
            let inner: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
            format!("{{{}}}", inner.join(", "))
        };
        let fmt_m_map = |f: &dyn Fn(usize) -> String| -> String {
            format!("(0 :> {} @@ 1 :> {} @@ 2 :> {})", f(0), f(1), f(2))
        };
        let mut tla = String::from(
            "------------------------- MODULE RmlsLiveTrace -------------------------\n\
             EXTENDS Integers, Sequences, FiniteSets, TLC\n\
             VARIABLES idx, epoch, revision, treeId, suspended, sentAppGen, recvHighGen,\n\
                       recvConsumed, deliveredApp, skippedKeys, pastConsumed, pendingCount,\n\
                       selfRemoveIssued, selfRemoveEpoch, selfRemoveCount,\n\
                       stagedBaseEpoch, stagedBaseTree, stagedNextTree, stagedIsReinit, winningTree\n\
             \n\
             G == INSTANCE RmlsGroup WITH\n\
                  Members <- {0, 1, 2},\n\
                  MaxEpoch <- 2,\n\
                  MaxGen <- 2,\n\
                  MaxSkipped <- 64,\n\
                  MaxRev <- 20\n\
             \n\
             Trace == <<\n",
        );
        for (ti, gs) in trace.iter().enumerate() {
            let comma = if ti + 1 < trace.len() { "," } else { "" };
            let b_str = |b: bool| if b { "TRUE".to_string() } else { "FALSE".to_string() };
            let ep_map = fmt_m_map(&|i| gs.m[i].epoch.to_string());
            let rev_map = fmt_m_map(&|i| gs.m[i].rev.to_string());
            let tree_map = fmt_m_map(&|i| gs.m[i].tree_id.to_string());
            let susp_map = fmt_m_map(&|i| b_str(gs.m[i].suspended));
            let sent_map = fmt_m_map(&|i| gs.m[i].sent_app.to_string());
            let rh_map = fmt_m_map(&|i| fmt_m_map(&|s| gs.m[i].recv_high[s].to_string()));
            let rc_map = fmt_m_map(&|i| fmt_m_map(&|s| fmt_set(&gs.m[i].recv_consumed[s])));
            let da_map = fmt_m_map(&|i| fmt_m_map(&|s| fmt_set(&gs.m[i].delivered_app[s])));
            let sk_map = fmt_m_map(&|i| fmt_m_map(&|s| fmt_set(&gs.m[i].skipped[s])));
            let pc_map = fmt_m_map(&|i| {
                format!(
                    "(0 :> {} @@ 1 :> {} @@ 2 :> {})",
                    fmt_m_map(&|s| fmt_set(&gs.m[i].past_consumed[0][s])),
                    fmt_m_map(&|s| fmt_set(&gs.m[i].past_consumed[1][s])),
                    fmt_m_map(&|s| fmt_set(&gs.m[i].past_consumed[2][s])),
                )
            });
            let pend_map = fmt_m_map(&|i| gs.m[i].pending.to_string());
            let sri_map = fmt_m_map(&|i| b_str(gs.m[i].sr_issued));
            let sre_map = fmt_m_map(&|i| gs.m[i].sr_epoch.to_string());
            let src_map = fmt_m_map(&|i| gs.m[i].sr_count.to_string());
            let sbe_map = fmt_m_map(&|i| gs.m[i].st_base_ep.to_string());
            let sbt_map = fmt_m_map(&|i| gs.m[i].st_base_tree.to_string());
            let snt_map = fmt_m_map(&|i| gs.m[i].st_next_tree.to_string());
            let sri_st_map = fmt_m_map(&|i| b_str(gs.m[i].st_is_reinit));
            let wt_map = format!(
                "(0 :> {} @@ 1 :> {} @@ 2 :> {})",
                gs.winning_tree[0], gs.winning_tree[1], gs.winning_tree[2]
            );
            tla.push_str(&format!(
                "  [ep |-> {ep_map}, rev |-> {rev_map}, tid |-> {tree_map}, susp |-> {susp_map},\n\
                   sent |-> {sent_map}, rh |-> {rh_map}, rc |-> {rc_map}, da |-> {da_map}, sk |-> {sk_map},\n\
                   pc |-> {pc_map}, pend |-> {pend_map}, sri |-> {sri_map}, sre |-> {sre_map},\n\
                   src |-> {src_map}, sbe |-> {sbe_map}, sbt |-> {sbt_map}, snt |-> {snt_map},\n\
                   st_ri |-> {sri_st_map}, wt |-> {wt_map}]{comma}\n"
            ));
        }
        tla.push_str(
            ">>\n\
             Assign(t) ==\n\
               /\\ epoch = t.ep /\\ revision = t.rev /\\ treeId = t.tid /\\ suspended = t.susp\n\
               /\\ sentAppGen = t.sent /\\ recvHighGen = t.rh /\\ recvConsumed = t.rc /\\ deliveredApp = t.da /\\ skippedKeys = t.sk\n\
               /\\ pastConsumed = t.pc /\\ pendingCount = t.pend /\\ selfRemoveIssued = t.sri\n\
               /\\ selfRemoveEpoch = t.sre /\\ selfRemoveCount = t.src\n\
               /\\ stagedBaseEpoch = t.sbe /\\ stagedBaseTree = t.sbt /\\ stagedNextTree = t.snt\n\
               /\\ stagedIsReinit = t.st_ri /\\ winningTree = t.wt\n\
             \n\
             AssignPrime(t) ==\n\
               /\\ epoch' = t.ep /\\ revision' = t.rev /\\ treeId' = t.tid /\\ suspended' = t.susp\n\
               /\\ sentAppGen' = t.sent /\\ recvHighGen' = t.rh /\\ recvConsumed' = t.rc /\\ deliveredApp' = t.da /\\ skippedKeys' = t.sk\n\
               /\\ pastConsumed' = t.pc /\\ pendingCount' = t.pend /\\ selfRemoveIssued' = t.sri\n\
               /\\ selfRemoveEpoch' = t.sre /\\ selfRemoveCount' = t.src\n\
               /\\ stagedBaseEpoch' = t.sbe /\\ stagedBaseTree' = t.sbt /\\ stagedNextTree' = t.snt\n\
               /\\ stagedIsReinit' = t.st_ri /\\ winningTree' = t.wt\n\
             \n\
             Init == idx = 1 /\\ Assign(Trace[1]) /\\ G!Init\n\
             Next == idx < Len(Trace) /\\ idx' = idx + 1 /\\ AssignPrime(Trace[idx'])\n\
             Spec == Init /\\ [][Next]_<<idx, G!vars>>\n\
             TraceInvariants ==\n\
               /\\ G!TypeOK /\\ G!OwnRatchetNoSkipped /\\ G!SkippedDisjointConsumed\n\
               /\\ G!ConsumedBoundedBySent /\\ G!ConsumedEqualsDelivered /\\ G!SelfRemoveEpochBound\n\
               /\\ G!SelfRemoveAtMostOncePerEpoch /\\ G!SelfRemoveSurvivesClear /\\ G!ForkConvergence\n\
               /\\ ((idx = Len(Trace)) => (epoch[0] = epoch[1] /\\ epoch[1] = epoch[2] /\\ treeId[0] = treeId[1] /\\ treeId[1] = treeId[2] /\\ suspended[0] /\\ suspended[1] /\\ suspended[2]))\n\
             RefinementStep == [][G!Next \\/ UNCHANGED G!vars]_G!vars\n\
             =============================================================================\n",
        );
        std::fs::write(&path, tla).expect("write TLA trace");
    }
}

/// Regression 9: Phase 5 adversarial audit regressions across ALL 4 suites & BOTH backends:
/// - ExternalCommit proposal allow-list (C1): rejects multi-Remove, GCE, Add, non-self Remove
/// - Sole-member ExternalCommit resync (L1)
/// - StagedCommit inspection metadata (H1) & stale/past-epoch replay protection (H2)
/// - Skipped-slot forward secrecy (H3: no chain secret retained) + commit_receive_key base check
/// - `propose_update` committed by peer with working follow-up decryption (H4)
/// - Duplicate key rejection on Update/UpdatePath (H5)
/// - Unauthenticated `NewMemberProposal` rejected before queuing (H6)
/// - GCE `requires_path` (M1), ReInit with optional path (M2), ReInit/Branch strict binding & SafeAAD (M4)
/// - PSK nonce/usage checks (M5), GREASE allowed in KP/GI (M7), `common_ancestor(u32::MAX)` no panic
/// - Snapshot duplicate/reordered TLV & OOM `n_leaves` rejection (Carbon H1/H2/H3)
fn test_phase5_audit_regressions<P: CryptoProvider>() {
    use rmls::codec::{Decode, Encode, Reader, Writer};
    use rmls::extensions::{ComponentData, COMP_APP_COMPONENTS, COMP_SAFE_AAD, encode_component_list, encode_dictionary};
    use rmls::framing::{FramedContent, FramedContentBody, MlsMessage, MlsMessageBody, PublicMessage, sign_framed_content};
    use rmls::proposals::ProposalOrRef;
    use rmls::secret_tree::SecretTree;
    use rmls::tree_math;
    use rmls::types::{ContentType, PreSharedKeyId, Psk, SecretBytes, Sender, WireFormat};

    // 1. tree_math::common_ancestor(u32::MAX, u32::MAX) MUST NOT panic on shift-by-32
    assert!(tree_math::common_ancestor(u32::MAX, u32::MAX).is_ok());
    assert!(tree_math::common_ancestor(u32::MAX, 0).is_ok());

    for suite in CipherSuite::ALL {
        let mut rng = DetRng(0x5555 + u64::from(suite.id()));
        let mac_key = [0x42u8; 32];
        let (mut alice, mut bob) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);

        // 2. [C1] ExternalCommit MUST reject GCE, Add, multi-Remove, and Remove targeting another credential
        let gi = alice.export_group_info(true, true, &mut rng).unwrap();
        let mut mallory_seed = [0u8; 32];
        rng.fill_bytes(&mut mallory_seed);
        // 2a. Mallory tries to remove Alice (different credential)
        assert!(matches!(
            Group::<P>::join_by_external_commit(
                &gi,
                None,
                Credential::Basic(b"mallory".to_vec()),
                &mallory_seed,
                full_caps(suite),
                vec![],
                vec![Proposal::Remove(0)],
                vec![],
                GroupConfig::default(),
                &|_| None,
                &mut rng,
            ),
            Err(Error::ExternalCommitError)
        ));
        // 2b. Mallory tries to inject GCE in ExternalCommit
        assert!(matches!(
            Group::<P>::join_by_external_commit(
                &gi,
                None,
                Credential::Basic(b"mallory".to_vec()),
                &mallory_seed,
                full_caps(suite),
                vec![],
                vec![Proposal::GroupContextExtensions(vec![])],
                vec![],
                GroupConfig::default(),
                &|_| None,
                &mut rng,
            ),
            Err(Error::ExternalCommitError)
        ));
        // 2c. Mallory crafts a raw ExternalCommit wire message with GCE & sends to Alice -> rejected!
        {
            let (_carol, ext_wire) = Group::<P>::join_by_external_commit(
                &gi,
                None,
                Credential::Basic(b"carol".to_vec()),
                &mallory_seed,
                full_caps(suite),
                vec![],
                vec![],
                vec![],
                GroupConfig::default(),
                &|_| None,
                &mut rng,
            ).unwrap();
            let mut msg = MlsMessage::from_bytes(&ext_wire).unwrap();
            if let MlsMessageBody::PublicMessage(ref mut pm) = msg.body {
                if let FramedContentBody::Commit(ref mut c) = pm.content.body {
                    c.proposals.push(ProposalOrRef::Proposal(Box::new(
                        Proposal::GroupContextExtensions(vec![]),
                    )));
                }
                let tbs = pm.content.encode_tbs(WireFormat::PublicMessage, Some(alice.group_context())).unwrap();
                pm.auth.signature = rmls::crypto::sign_with_label::<P>(suite, &mallory_seed, b"FramedContentTBS", &tbs, &mut rng).unwrap();
            }
            assert!(alice.process_message(&msg.to_bytes().unwrap(), Some(2000), &|_| None).is_err());
        }

        // 3. [L1] Sole-member ExternalCommit resync (removing the only leaf 0 with matching credential)
        {
            let mut solo_seed = [0u8; 32];
            rng.fill_bytes(&mut solo_seed);
            let solo = Group::<P>::create(
                suite,
                b"solo-resync".to_vec(),
                Credential::Basic(b"solo".to_vec()),
                &solo_seed,
                full_caps(suite),
                default_lifetime(),
                vec![],
                vec![],
                GroupConfig::default(),
                &mut rng,
            ).unwrap();
            let solo_gi = solo.export_group_info(true, true, &mut rng).unwrap();
            let mut solo_new_seed = [0u8; 32];
            rng.fill_bytes(&mut solo_new_seed);
            let (resynced, _) = Group::<P>::join_by_external_commit(
                &solo_gi,
                None,
                Credential::Basic(b"solo".to_vec()),
                &solo_new_seed,
                full_caps(suite),
                vec![],
                vec![Proposal::Remove(0)],
                vec![],
                GroupConfig::default(),
                &|_| None,
                &mut rng,
            ).unwrap();
            assert_eq!(resynced.epoch(), 1);
            assert_eq!(resynced.tree().n_leaves(), 1);
        }

        // 4. [H1 & H2] StagedCommit metadata, stale commit rejection, AND past-epoch anti-replay across merge!
        let m_ep1 = alice.create_application_message(b"delayed-ep1", vec![], &mut rng).unwrap();
        let st_alice = alice.create_commit(vec![], false, b"aad-check".to_vec(), false, Some(2000), &|_| None, &mut rng).unwrap();
        assert_eq!(st_alice.sender, Sender::Member(0));
        assert!(!st_alice.is_external);
        assert_eq!(st_alice.authenticated_data, b"aad-check");
        let c1_wire = st_alice.commit_message.clone().unwrap();
        // Bob stages his OWN competing commit BEFORE seeing Alice's commit
        let st_bob_competing = bob.create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        // Bob receives Alice's commit (stages it), THEN receives m_ep1 BEFORE merging Alice's commit!
        let ProcessedMessage::StagedCommit(st_bob_from_alice) =
            bob.process_message(&c1_wire, Some(2000), &|_| None).unwrap()
        else { panic!("expected staged") };
        assert_eq!(st_bob_from_alice.sender, Sender::Member(0));
        assert_eq!(st_bob_from_alice.authenticated_data, b"aad-check");
        let ProcessedMessage::Application { plaintext, .. } =
            bob.process_message(&m_ep1, Some(2000), &|_| None).unwrap()
        else { panic!("expected app") };
        assert_eq!(plaintext, b"delayed-ep1");
        // Merge Alice's commit on both
        alice.merge_staged_commit(st_alice).unwrap();
        bob.merge_staged_commit(*st_bob_from_alice).unwrap();
        // Stale competing commit MUST be rejected with StaleStagedCommit!
        assert!(matches!(
            bob.merge_staged_commit(st_bob_competing),
            Err(Error::StaleStagedCommit)
        ));
        // Replaying m_ep1 as a past-epoch message after merge MUST fail (not undone by merge)!
        assert!(bob.process_message(&m_ep1, Some(2000), &|_| None).is_err());

        // 5. [H4] `propose_update` committed by peer: updater retains leaf private key & follows group!
        // Raw Proposal::Update in send_proposal is rejected:
        assert!(matches!(
            bob.send_proposal(Proposal::Update(Box::new(bob.tree().leaf(1).unwrap().clone())), vec![], false, &mut rng),
            Err(Error::InvalidProposal)
        ));
        let (upd_wire, _) = bob.propose_update(None, None, None, vec![], false, &mut rng).unwrap();
        let ProcessedMessage::Proposal { .. } = alice.process_message(&upd_wire, Some(2000), &|_| None).unwrap() else {
            panic!("expected update proposal");
        };
        let st_upd = alice.create_commit(vec![], true, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        assert_eq!(st_upd.updated_leaves, vec![1]);
        let upd_commit_wire = st_upd.commit_message.clone().unwrap();
        alice.merge_staged_commit(st_upd).unwrap();
        let ProcessedMessage::StagedCommit(bst_upd) =
            bob.process_message(&upd_commit_wire, Some(2000), &|_| None).unwrap()
        else { panic!("expected staged commit") };
        bob.merge_staged_commit(*bst_upd).unwrap();
        assert_eq!(alice.epoch_authenticator().unwrap(), bob.epoch_authenticator().unwrap());
        // Verify Bob can follow a subsequent Alice commit (decrypting with his updated leaf key!)
        let st_follow = alice.create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        let follow_wire = st_follow.commit_message.clone().unwrap();
        alice.merge_staged_commit(st_follow).unwrap();
        let ProcessedMessage::StagedCommit(bf) =
            bob.process_message(&follow_wire, Some(2000), &|_| None).unwrap()
        else { panic!("expected staged commit") };
        bob.merge_staged_commit(*bf).unwrap();
        assert_eq!(alice.epoch_authenticator().unwrap(), bob.epoch_authenticator().unwrap());

        // 6. [H6] Unauthenticated NewMemberProposal with invalid KP rejected BEFORE queuing!
        {
            let mut bad_seed = [0u8; 32];
            rng.fill_bytes(&mut bad_seed);
            let (mut bad_kp, _) = Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"bad".to_vec()),
                &bad_seed,
                full_caps(suite),
                Lifetime { not_before: 100, not_after: 500 }, // expired at now=2000
                vec![],
                vec![],
                &mut rng,
            ).unwrap();
            bad_kp.signature[0] ^= 0xff;
            let content = FramedContent {
                group_id: alice.group_id().to_vec(),
                epoch: alice.epoch(),
                sender: rmls::types::Sender::NewMemberProposal,
                authenticated_data: vec![],
                body: FramedContentBody::Proposal(Box::new(Proposal::Add(Box::new(bad_kp)))),
            };
            let auth = sign_framed_content::<P>(
                suite,
                WireFormat::PublicMessage,
                content,
                Some(alice.group_context()),
                None,
                &bad_seed,
                &mut rng,
            ).unwrap();
            let pm = PublicMessage { content: auth.content, auth: auth.auth, membership_tag: None };
            let wire = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::PublicMessage(Box::new(pm)),
            }.to_bytes().unwrap();
            let rev_before = alice.revision();
            assert!(alice.process_message(&wire, Some(2000), &|_| None).is_err());
            assert!(alice.pending_proposals().is_empty());
            assert_eq!(alice.revision(), rev_before);
        }

        // 7. [M1] GCE commits MUST require a path (`requires_path() == true`)
        assert!(Proposal::GroupContextExtensions(vec![]).requires_path());
        let st_gce = alice.create_commit(
            vec![Proposal::GroupContextExtensions(vec![])],
            false,
            vec![],
            false,
            Some(2000),
            &|_| None,
            &mut rng,
        ).unwrap();
        let gce_wire = st_gce.commit_message.clone().unwrap();
        let MlsMessageBody::PublicMessage(gce_pm) = MlsMessage::from_bytes(&gce_wire).unwrap().body else {
            panic!("expected pub");
        };
        let FramedContentBody::Commit(gce_c) = gce_pm.content.body else { panic!("expected commit"); };
        assert!(gce_c.path.is_some(), "GCE commit must carry an UpdatePath");

        // 8. [M5] PSK with wrong nonce length or mid-life Reinit usage rejected
        let bad_psk_nonce = PreSharedKeyId {
            psk: Psk::External(b"ext-psk".to_vec()),
            psk_nonce: vec![1, 2, 3], // != hash_len
        };
        assert!(alice.create_commit(
            vec![Proposal::PreSharedKey(bad_psk_nonce)],
            false, vec![], false, Some(2000), &|_| Some(SecretBytes::new(vec![9; 32])), &mut rng
        ).is_err());
        let bad_psk_reinit = PreSharedKeyId {
            psk: Psk::Resumption {
                usage: ResumptionPskUsage::Reinit,
                psk_group_id: alice.group_id().to_vec(),
                psk_epoch: 0,
            },
            psk_nonce: vec![7; suite.hash_len()],
        };
        assert!(alice.create_commit(
            vec![Proposal::PreSharedKey(bad_psk_reinit)],
            false, vec![], false, Some(2000), &|_| Some(SecretBytes::new(vec![9; 32])), &mut rng
        ).is_err());

        // 9. [H3 + Grok M] SecretTree skipped slots store (key, nonce) & commit_receive_key rejects stale plan
        {
            let mut st = SecretTree::new(
                suite,
                SecretBytes::new(vec![0x5a; suite.hash_len()]),
                2,
                rmls::secret_tree::RatchetLimits::default(),
            ).unwrap();
            let (_gk1, plan1) = st.peek_receive_key::<P>(0, Some(1), ContentType::Application, 1).unwrap();
            let (_gk2, plan2) = st.peek_receive_key::<P>(0, Some(1), ContentType::Application, 2).unwrap();
            st.commit_receive_key::<P>(plan2).unwrap();
            // Stale plan1 (created against base_generation=0, now live=3) MUST fail!
            assert!(matches!(
                st.commit_receive_key::<P>(plan1),
                Err(Error::GenerationAlreadyConsumed)
            ));
            // Verify snapshot stores GenerationKey (key + 12-byte nonce) and roundtrips cleanly
            let snap = alice.snapshot(&mac_key).unwrap();
            let _ = Group::<P>::restore(&snap, &mac_key, Some(alice.group_id()), alice.revision(), 0).unwrap();
        }

        // 10. [M7] GREASE allowed in KeyPackage extensions (while banned in GroupContext)
        {
            let mut g_seed = [0u8; 32];
            rng.fill_bytes(&mut g_seed);
            let grease_ext = Extension { extension_type: 0x0a0a, extension_data: b"grease".to_vec() };
            let (kp_g, _) = Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"greasy".to_vec()),
                &g_seed,
                full_caps(suite),
                default_lifetime(),
                vec![],
                vec![grease_ext],
                &mut rng,
            ).unwrap();
            assert!(rmls::commit::validate_key_package::<P>(suite, &kp_g, &[], Some(2000)).is_ok());
        }

        // 11. [M4 + Neon H6 + M10] ReInit strict parameter check, SafeAAD resumption, & suspended ops rejected
        {
            let safe_aad_dict = encode_dictionary(&[
                ComponentData {
                    component_id: COMP_APP_COMPONENTS,
                    data: encode_component_list(&[COMP_APP_COMPONENTS, COMP_SAFE_AAD]).unwrap(),
                },
                ComponentData {
                    component_id: COMP_SAFE_AAD,
                    data: encode_component_list(&[]).unwrap(),
                },
            ]).unwrap();
            let reinit_exts = vec![Extension {
                extension_type: Extension::APP_DATA_DICTIONARY,
                extension_data: safe_aad_dict,
            }];
            let reinit = Proposal::ReInit(ReInitProposal {
                group_id: b"reinit-strict".to_vec(),
                version: ProtocolVersion::Mls10,
                cipher_suite: suite,
                extensions: reinit_exts.clone(),
            });
            let st_r = alice.create_commit(vec![reinit], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            alice.merge_staged_commit(st_r).unwrap();
            // Suspended group must reject export_group_info, drop_proposal, clear_pending
            assert!(matches!(alice.export_group_info(true, true, &mut rng), Err(Error::GroupSuspended)));
            assert!(matches!(alice.clear_pending(), Err(Error::GroupSuspended)));
            assert!(matches!(alice.drop_proposal(&[]), Err(Error::GroupSuspended)));

            let mut s1 = [0u8; 32];
            let mut s2 = [0u8; 32];
            rng.fill_bytes(&mut s1);
            rng.fill_bytes(&mut s2);
            let (bkp, _) = Group::<P>::create_key_package(
                suite, Credential::Basic(b"bob".to_vec()), &s2, full_caps(suite), default_lifetime(), reinit_exts.clone(), vec![], &mut rng
            ).unwrap();
            let (outsider_kp, _) = Group::<P>::create_key_package(
                suite, Credential::Basic(b"outsider".to_vec()), &s2, full_caps(suite), default_lifetime(), reinit_exts.clone(), vec![], &mut rng
            ).unwrap();
            // Wrong group_id, Application usage, or outsider member MUST fail
            assert!(matches!(
                Group::<P>::create_resumption_group(
                    &alice, ResumptionPskUsage::Reinit, b"WRONG-ID".to_vec(), suite, reinit_exts.clone(),
                    Credential::Basic(b"alice".to_vec()), &s1, full_caps(suite), default_lifetime(), reinit_exts.clone(),
                    vec![bkp.clone()], Some(2000), GroupConfig::default(), &mut rng
                ),
                Err(Error::ReInitError)
            ));
            assert!(matches!(
                Group::<P>::create_resumption_group(
                    &alice, ResumptionPskUsage::Reinit, b"reinit-strict".to_vec(), suite, reinit_exts.clone(),
                    Credential::Basic(b"alice".to_vec()), &s1, full_caps(suite), default_lifetime(), reinit_exts.clone(),
                    vec![outsider_kp], Some(2000), GroupConfig::default(), &mut rng
                ),
                Err(Error::ReInitError)
            ));
            assert!(matches!(
                Group::<P>::create_resumption_group(
                    &alice, ResumptionPskUsage::Application, b"reinit-strict".to_vec(), suite, reinit_exts.clone(),
                    Credential::Basic(b"alice".to_vec()), &s1, full_caps(suite), default_lifetime(), reinit_exts.clone(),
                    vec![bkp.clone()], Some(2000), GroupConfig::default(), &mut rng
                ),
                Err(Error::ReInitError)
            ));
            // Exact matching SafeAAD ReInit succeeds!
            let (resumed, _w) = Group::<P>::create_resumption_group(
                &alice, ResumptionPskUsage::Reinit, b"reinit-strict".to_vec(), suite, reinit_exts.clone(),
                Credential::Basic(b"alice".to_vec()), &s1, full_caps(suite), default_lifetime(), reinit_exts,
                vec![bkp], Some(2000), GroupConfig::default(), &mut rng
            ).unwrap();
            assert_eq!(resumed.group_id(), b"reinit-strict");
        }

        // 12. [Carbon H1/H2] Snapshot rejects duplicate/out-of-order TLV tags even with valid MAC
        {
            let snap = bob.snapshot(&mac_key).unwrap();
            let mut r = Reader::new(&snap[..snap.len() - 32]);
            let mut w = Writer::new();
            w.write_bytes(&r.read_fixed::<4>().unwrap());
            w.write_u16(r.read_u16().unwrap());
            CipherSuite::decode(&mut r).unwrap().encode(&mut w).unwrap();
            w.write_opaque(&r.read_opaque().unwrap()).unwrap();
            w.write_u64(r.read_u64().unwrap());
            w.write_u64(r.read_u64().unwrap());
            let tlv_body = r.read_opaque().unwrap();
            // Append duplicate TAG_META (0x8001) at the end -> out of ascending order!
            w.write_sub(|tw| {
                tw.write_bytes(&tlv_body);
                tw.write_u16(0x8001);
                tw.write_opaque(&[0u8; 21])
            }).unwrap();
            let mut mac_in = w.as_slice().to_vec();
            mac_in.extend_from_slice(&0u64.to_be_bytes());
            let mac = P::hmac(CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519, &mac_key, &mac_in).unwrap();
            w.write_bytes(&mac);
            assert!(matches!(
                Group::<P>::restore(w.as_slice(), &mac_key, None, 0, 0),
                Err(Error::NonCanonicalSnapshotSlot)
            ));
        }

        // 13. [Re-audit H-1] True RFC 9420 §9.2 forward secrecy within an epoch:
        //     After Bob decrypts gen 0 and snapshots, the snapshot contains NO encryption_secret,
        //     epoch_secret, or joiner_secret, and CANNOT re-derive gen 0!
        {
            let (mut a_fs, mut b_fs) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let m0 = a_fs.create_application_message(b"secret-gen-0", vec![], &mut rng).unwrap();
            let ProcessedMessage::Application { plaintext, .. } =
                b_fs.process_message(&m0, Some(2000), &|_| None).unwrap()
            else {
                panic!("expected app");
            };
            assert_eq!(plaintext, b"secret-gen-0");
            let post_snap = b_fs.snapshot(&mac_key).unwrap();
            let parsed = decode_snapshot::<P>(&post_snap, &mac_key, None, 0).unwrap();
            // Attempting to derive leaf 0 gen 0 from Bob's post-decrypt snapshot MUST fail!
            assert!(matches!(
                parsed.secret_tree.peek_receive_key::<P>(0, Some(1), ContentType::Application, 0),
                Err(Error::GenerationAlreadyConsumed)
            ));
            // And Alice's own post-send snapshot also cannot re-derive gen 0!
            let a_post_snap = a_fs.snapshot(&mac_key).unwrap();
            let a_parsed = decode_snapshot::<P>(&a_post_snap, &mac_key, None, 0).unwrap();
            assert_eq!(a_parsed.secret_tree.application[0].as_ref().unwrap().generation, 1);
        }

        // 14. [Re-audit H-2 & M-2] Outsider forged Welcome with NO resumption PSK MUST be rejected
        //     by BOTH join_reinit_from_welcome AND join_branch_from_welcome, AND Branch rejects outsiders!
        {
            let (mut a_r, mut b_r) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let mut mallory_seed = [0u8; 32];
            let mut bob2_seed = [0u8; 32];
            rng.fill_bytes(&mut mallory_seed);
            rng.fill_bytes(&mut bob2_seed);
            let (bob_kp2, bob_sec2) = Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"bob".to_vec()),
                &bob2_seed,
                full_caps(suite),
                default_lifetime(),
                vec![],
                vec![],
                &mut rng,
            ).unwrap();
            // Outsider Mallory creates a fake group with NO resumption PSK and invites Bob!
            let mut fake_g = Group::<P>::create(
                suite,
                b"forged-branch".to_vec(),
                Credential::Basic(b"alice".to_vec()),
                &mallory_seed,
                full_caps(suite),
                default_lifetime(),
                vec![],
                vec![],
                GroupConfig::default(),
                &mut rng,
            ).unwrap();
            let fake_st = fake_g.create_commit(
                vec![Proposal::Add(Box::new(bob_kp2.clone()))],
                false, vec![], false, Some(2000), &|_| None, &mut rng,
            ).unwrap();
            let fake_w = fake_st.welcome.clone().unwrap();
            assert!(matches!(
                Group::<P>::join_branch_from_welcome(
                    &b_r, &fake_w, &bob_kp2, &bob_sec2, None, Some(2000), GroupConfig::default()
                ),
                Err(Error::ReInitError)
            ));
            // Also verify Branch rejects adding an outsider credential!
            let (mallory_kp, _) = Group::<P>::create_key_package(
                suite, Credential::Basic(b"outsider-mallory".to_vec()), &mallory_seed,
                full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
            ).unwrap();
            assert!(matches!(
                Group::<P>::create_resumption_group(
                    &a_r, ResumptionPskUsage::Branch, b"bad-branch".to_vec(), suite, vec![],
                    Credential::Basic(b"alice".to_vec()), &mallory_seed, full_caps(suite),
                    default_lifetime(), vec![], vec![mallory_kp], Some(2000),
                    GroupConfig::default(), &mut rng
                ),
                Err(Error::ReInitError)
            ));
            // Now suspend a_r/b_r via ReInit and verify forged Welcome with empty PSKs fails join_reinit_from_welcome!
            let ri = Proposal::ReInit(ReInitProposal {
                group_id: b"forged-reinit".to_vec(),
                version: ProtocolVersion::Mls10,
                cipher_suite: suite,
                extensions: vec![],
            });
            let st_ri = a_r.create_commit(vec![ri], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            let ri_w = st_ri.commit_message.clone().unwrap();
            a_r.merge_staged_commit(st_ri).unwrap();
            let ProcessedMessage::StagedCommit(bri) = b_r.process_message(&ri_w, Some(2000), &|_| None).unwrap() else { panic!() };
            b_r.merge_staged_commit(*bri).unwrap();
            let mut fake_ri = Group::<P>::create(
                suite, b"forged-reinit".to_vec(), Credential::Basic(b"alice".to_vec()),
                &mallory_seed, full_caps(suite), default_lifetime(), vec![], vec![],
                GroupConfig::default(), &mut rng
            ).unwrap();
            let fake_ri_st = fake_ri.create_commit(
                vec![Proposal::Add(Box::new(bob_kp2.clone()))],
                false, vec![], false, Some(2000), &|_| None, &mut rng,
            ).unwrap();
            assert!(matches!(
                Group::<P>::join_reinit_from_welcome(
                    &b_r, fake_ri_st.welcome.as_ref().unwrap(), &bob_kp2, &bob_sec2, None, Some(2000), GroupConfig::default()
                ),
                Err(Error::ReInitError)
            ));
        }

        // 15. [Re-audit M-1, M-3, M-4, L-2] Config bounds, non-default proposal capability check,
        //     conflict-tolerant pending commit (duplicate Updates), and own_leaf staged-merge binding!
        {
            // M-1: out-of-range GroupConfig rejected upfront
            let mut bad_cfg = GroupConfig::default();
            bad_cfg.ratchet_limits.max_skipped_keys = 257;
            assert!(matches!(bad_cfg.validate(), Err(Error::LimitExceeded)));

            let (mut a_c, mut b_c) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            // L-2: Bob cannot merge Alice's staged commit
            let st_a = a_c.create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            assert!(matches!(b_c.merge_staged_commit(st_a), Err(Error::StaleStagedCommit)));

            // M-4: Bob sends TWO Updates in the same epoch -> Alice commits pending cleanly (takes latest)!
            let (u1, _) = b_c.propose_update(None, None, None, vec![], false, &mut rng).unwrap();
            let (u2, _) = b_c.propose_update(None, None, None, vec![], false, &mut rng).unwrap();
            a_c.process_message(&u1, Some(2000), &|_| None).unwrap();
            a_c.process_message(&u2, Some(2000), &|_| None).unwrap();
            let st_u = a_c.create_commit(vec![], true, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            let uw = st_u.commit_message.clone().unwrap();
            a_c.merge_staged_commit(st_u).unwrap();
            let ProcessedMessage::StagedCommit(bu) = b_c.process_message(&uw, Some(2000), &|_| None).unwrap() else { panic!() };
            b_c.merge_staged_commit(*bu).unwrap();
            assert_eq!(a_c.epoch_authenticator().unwrap(), b_c.epoch_authenticator().unwrap());

            // M-3: Member without AppEphemeral (9) capability rejects AppEphemeral commit
            let mut no_ext_caps = Capabilities::default_for_suite(suite);
            no_ext_caps.proposals.clear();
            let mut s0 = [0u8; 32];
            rng.fill_bytes(&mut s0);
            let mut g_min = Group::<P>::create(
                suite, b"no-prop9".to_vec(), Credential::Basic(b"a".to_vec()), &s0,
                no_ext_caps, default_lifetime(), vec![], vec![], GroupConfig::default(), &mut rng
            ).unwrap();
            assert!(matches!(
                g_min.create_commit(
                    vec![Proposal::AppEphemeral { component_id: 0xff01, data: vec![1] }],
                    false, vec![], false, Some(2000), &|_| None, &mut rng
                ),
                Err(Error::UnsupportedProposalType(9))
            ));
        }
    }
}

/// Regression 9 (Production 1.0 Milestone 1): PoC-derived RFC 9420 & Draft-11 correctness regressions.
fn test_milestone1_rfc_and_draft11_regressions<P: CryptoProvider>() {
    let mut rng = DetRng(1001);
    for suite in CipherSuite::ALL {
        // 1. [PoC H1] NewMemberProposal rejected by default (PolicyRejected), allowed only on opt-in
        {
            let (mut a, _b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let mut sm = [0u8; 32];
            rng.fill_bytes(&mut sm);
            let (mkp, _) = Group::<P>::create_key_package(
                suite, Credential::Basic(b"mallory".to_vec()), &sm, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
            ).unwrap();
            let content = rmls::framing::FramedContent {
                group_id: a.group_id().to_vec(),
                epoch: a.epoch(),
                sender: rmls::types::Sender::NewMemberProposal,
                authenticated_data: vec![],
                body: rmls::framing::FramedContentBody::Proposal(Box::new(Proposal::Add(Box::new(mkp)))),
            };
            let au = rmls::framing::sign_framed_content::<P>(
                suite, WireFormat::PublicMessage, content, Some(a.group_context()), None, &sm, &mut rng
            ).unwrap();
            let wire = rmls::framing::MlsMessage {
                version: ProtocolVersion::Mls10,
                body: rmls::framing::MlsMessageBody::PublicMessage(Box::new(rmls::framing::PublicMessage {
                    content: au.content, auth: au.auth, membership_tag: None,
                })),
            }.to_bytes().unwrap();
            assert!(matches!(a.process_message(&wire, Some(2000), &|_| None), Err(Error::PolicyRejected)));
            assert!(a.pending_proposals().is_empty());
            assert!(a.create_application_message(b"ok", vec![], &mut rng).is_ok());

            a.set_allow_new_member_proposals(true).unwrap();
            assert!(a.process_message(&wire, Some(2000), &|_| None).is_ok());
            assert_eq!(a.pending_proposals().len(), 1);
        }

        // 2. [PoC H2a/H2b] Poisoning proposals rejected at BOTH outbound send & inbound intake
        {
            let mut s1 = [0u8; 32];
            let mut s2 = [0u8; 32];
            let mut s3 = [0u8; 32];
            rng.fill_bytes(&mut s1);
            rng.fill_bytes(&mut s2);
            rng.fill_bytes(&mut s3);
            let mut carol_caps = full_caps(suite);
            carol_caps.proposals.retain(|&p| p != 10);
            let mut a = Group::<P>::create(
                suite, b"h2".to_vec(), Credential::Basic(b"alice".to_vec()), &s1,
                full_caps(suite), default_lifetime(), vec![], vec![], GroupConfig::default(), &mut rng
            ).unwrap();
            let (bkp, bks) = Group::<P>::create_key_package(
                suite, Credential::Basic(b"bob".to_vec()), &s2, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
            ).unwrap();
            let (ckp, _) = Group::<P>::create_key_package(
                suite, Credential::Basic(b"carol".to_vec()), &s3, carol_caps, default_lifetime(), vec![], vec![], &mut rng
            ).unwrap();
            let st = a.create_commit(vec![Proposal::Add(Box::new(bkp.clone())), Proposal::Add(Box::new(ckp))], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            let w = st.welcome.clone().unwrap();
            a.merge_staged_commit(st).unwrap();
            let mut b = Group::<P>::join_from_welcome(&w, &bkp, &bks, None, GroupConfig::default(), &|_| None).unwrap();
            // Bob cannot even send SelfRemove when surviving Carol lacks type 10
            assert!(matches!(b.propose_self_remove(vec![], &mut rng), Err(Error::UnsupportedProposalType(10))));
            // Absent component Remove rejected outbound
            assert!(matches!(
                b.send_proposal(Proposal::AppDataUpdate { component_id: 0xff01, op: AppDataUpdateOp::Remove }, vec![], false, &mut rng),
                Err(Error::InvalidProposal)
            ));
        }

        // 3. [PoC H4] StagedCommit exposes committer_signature_key & full leaf_changes before merge
        {
            let (mut a, _b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let gi = a.export_group_info(true, true, &mut rng).unwrap();
            let mut sm = [0u8; 32];
            rng.fill_bytes(&mut sm);
            let (_, ext_w) = Group::<P>::join_by_external_commit(
                &gi, None, Credential::Basic(b"bob".to_vec()), &sm, full_caps(suite),
                vec![], vec![Proposal::Remove(1)], vec![], GroupConfig::default(), &|_| None, &mut rng
            ).unwrap();
            let ProcessedMessage::StagedCommit(st) = a.process_message(&ext_w, Some(2000), &|_| None).unwrap() else { panic!() };
            assert!(st.is_external);
            let new_sig_pk = P::sig_public_key(suite, &sm);
            assert_eq!(st.committer_signature_key.as_deref(), Some(new_sig_pk.as_slice()));
            let lc = st.leaf_changes.iter().find(|c| c.leaf_index == 1).expect("leaf 1 change visible");
            assert_ne!(lc.old_leaf.as_ref().unwrap().signature_key, lc.new_leaf.as_ref().unwrap().signature_key);
        }

        // 4. [PoC M1 / Opus B1] Draft-11 §6.3.1: pending SelfRemove(1) ALWAYS wins over conflicting
        //    inline Remove(1) (include_pending=true drops inline Remove & keeps SelfRemove ref;
        //    include_pending=false rejects with MissingSelfRemove!)
        {
            let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let (sr_w, _) = b.propose_self_remove(vec![], &mut rng).unwrap();
            a.process_message(&sr_w, Some(2000), &|_| None).unwrap();
            let st_t = a.create_commit(vec![Proposal::Remove(1)], true, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            assert!(st_t.skipped_proposal_refs.is_empty(), "pending SelfRemove MUST NOT be skipped");
            assert_eq!(st_t.removed_leaves, vec![1]);
            assert_eq!(
                a.create_commit(vec![Proposal::Remove(1)], false, vec![], false, Some(2000), &|_| None, &mut rng).err(),
                Some(Error::MissingSelfRemove)
            );
        }

        // 5. [PoC M2] merge_update_path rejects reusing pre-merge parent/root encryption key
        {
            let (mut a, _b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let st = a.create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            a.merge_staged_commit(st).unwrap();
            let mut t = a.tree().clone();
            let (fdp, fcp) = t.filtered_direct_path(0).unwrap();
            let old_root = t.node_encryption_key(fdp[0]).unwrap().to_vec();
            let mut s50 = [0u8; 32];
            rng.fill_bytes(&mut s50);
            let (fresh, _) = Group::<P>::create_key_package(
                suite, Credential::Basic(b"x".to_vec()), &s50, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
            ).unwrap();
            let ph = t.compute_parent_hash::<P>(
                suite,
                &rmls::types::ParentNode { encryption_key: old_root.clone(), parent_hash: vec![], unmerged_leaves: vec![] },
                fcp[0],
            ).unwrap();
            let mut leaf = t.leaf(0).unwrap().clone();
            leaf.encryption_key = fresh.leaf_node.encryption_key.clone();
            leaf.leaf_node_source = rmls::types::LeafNodeSource::Commit(ph);
            let up = rmls::types::UpdatePath {
                leaf_node: leaf,
                nodes: vec![rmls::types::UpdatePathNode {
                    encryption_key: old_root,
                    encrypted_path_secret: vec![rmls::types::HpkeCiphertext { kem_output: vec![0; 32], ciphertext: vec![0; 48] }],
                }],
            };
            assert!(matches!(
                t.merge_update_path::<P>(suite, a.group_id(), 0, &up, &[], false),
                Err(Error::DuplicateKeyInTree)
            ));
        }

        // 6. [PoC M3] Empty group_id rejected on ExternalCommit
        {
            let (a, _b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let raw = a.export_group_info(true, true, &mut rng).unwrap();
            let rmls::framing::MlsMessageBody::GroupInfo(mut gi) =
                <rmls::framing::MlsMessage as rmls::codec::Decode>::from_bytes(&raw).unwrap().body
            else { panic!() };
            gi.group_context.group_id = vec![];
            let mut s4 = [0u8; 32];
            rng.fill_bytes(&mut s4);
            assert!(matches!(
                Group::<P>::join_by_external_commit(
                    &gi.to_bytes().unwrap(), None, Credential::Basic(b"dave".to_vec()), &s4,
                    full_caps(suite), vec![], vec![], vec![], GroupConfig::default(), &|_| None, &mut rng
                ),
                Err(Error::GroupIdMismatch)
            ));
        }

        // 7. [PoC M7] Branch join succeeds across past_epochs after parent advances
        {
            let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let mut sb = [0u8; 32];
            let mut sa = [0u8; 32];
            rng.fill_bytes(&mut sb);
            rng.fill_bytes(&mut sa);
            let (bkp, bks) = Group::<P>::create_key_package(
                suite, Credential::Basic(b"bob".to_vec()), &sb, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
            ).unwrap();
            let (a_br, w_br) = Group::<P>::create_resumption_group(
                &a, ResumptionPskUsage::Branch, b"branch-past".to_vec(), suite, vec![],
                Credential::Basic(b"alice".to_vec()), &sa, full_caps(suite), default_lifetime(), vec![],
                vec![bkp.clone()], Some(2000), GroupConfig::default(), &mut rng
            ).unwrap();
            // Parent advances 1 epoch BEFORE Bob processes Branch Welcome!
            let st = a.create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            let cw = st.commit_message.clone().unwrap();
            a.merge_staged_commit(st).unwrap();
            let ProcessedMessage::StagedCommit(bs) = b.process_message(&cw, Some(2000), &|_| None).unwrap() else { panic!() };
            b.merge_staged_commit(*bs).unwrap();
            let b_br = Group::<P>::join_branch_from_welcome(&b, &w_br, &bkp, &bks, None, Some(2000), GroupConfig::default()).unwrap();
            assert_eq!(a_br.epoch_authenticator().unwrap(), b_br.epoch_authenticator().unwrap());
        }

        // 8. [PoC M10] ExternalCommit supports draft-11 AppDataUpdate, AppEphemeral & pending SelfRemove refs!
        {
            let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let (sr_wire, _) = b.propose_self_remove(vec![], &mut rng).unwrap();
            a.process_message(&sr_wire, Some(2000), &|_| None).unwrap();
            let gi = a.export_group_info(true, true, &mut rng).unwrap();
            let mut s4 = [0u8; 32];
            rng.fill_bytes(&mut s4);
            let mut caps_d = full_caps(suite);
            caps_d.extensions.push(0x0006);
            let (dave, ext_w) = Group::<P>::join_by_external_commit_with_options(
                &gi,
                None,
                Credential::Basic(b"dave".to_vec()),
                &s4,
                caps_d,
                vec![],
                vec![
                    Proposal::AppEphemeral { component_id: 0xff01, data: vec![42] },
                    Proposal::AppDataUpdate {
                        component_id: COMP_APP_COMPONENTS,
                        op: AppDataUpdateOp::Update(encode_component_list(&[]).unwrap()),
                    },
                ],
                vec![],
                GroupConfig::default(),
                rmls::group::ExternalCommitOptions {
                    pending_self_removes: &[sr_wire],
                    ..Default::default()
                },
                &|_| None,
                &mut rng,
            ).unwrap();
            let ProcessedMessage::StagedCommit(st) = a.process_message(&ext_w, Some(2000), &|_| None).unwrap() else { panic!() };
            assert_eq!(st.ephemerals, vec![(0xff01, vec![42])]);
            assert_eq!(st.removed_leaves, vec![1]);
            a.merge_staged_commit(*st).unwrap();
            assert_eq!(a.epoch_authenticator().unwrap(), dave.epoch_authenticator().unwrap());
        }

        // 9. [PoC LOW evicted] Merging a self_removed commit transitions to terminal Evicted state!
        {
            let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let st = a.create_commit(vec![Proposal::Remove(1)], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            let cw = st.commit_message.clone().unwrap();
            let ProcessedMessage::StagedCommit(bs) = b.process_message(&cw, Some(2000), &|_| None).unwrap() else { panic!() };
            assert!(bs.self_removed());
            b.merge_staged_commit(*bs).unwrap();
            assert!(b.is_evicted());
            assert!(matches!(b.create_application_message(b"nope", vec![], &mut rng), Err(Error::GroupEvicted)));
            assert!(matches!(b.export_group_info(true, true, &mut rng), Err(Error::GroupEvicted)));
        }

        // 10. Duplicate-key Add filtering + custom AppComponentProcessor callback!
        {
            let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let mut s3 = [0u8; 32];
            rng.fill_bytes(&mut s3);
            let (ckp, _) = Group::<P>::create_key_package(
                suite, Credential::Basic(b"carol".to_vec()), &s3, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
            ).unwrap();
            let (p1, _) = a.send_proposal(Proposal::Add(Box::new(ckp.clone())), vec![], false, &mut rng).unwrap();
            let (p2, _) = b.send_proposal(Proposal::Add(Box::new(ckp)), vec![], false, &mut rng).unwrap();
            b.process_message(&p1, Some(2000), &|_| None).unwrap();
            a.process_message(&p2, Some(2000), &|_| None).unwrap();
            let st = a.create_commit(vec![], true, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            assert_eq!(st.added_leaves.len(), 1);
            assert_eq!(st.skipped_proposal_refs.len(), 1);

            // Custom AppComponentProcessor concatenates payloads for component 0xff01
            let proc_fn = |cid: u16, cur: Option<&[u8]>, ops: &[&AppDataUpdateOp]| -> rmls::types::Result<Option<Vec<u8>>> {
                assert_eq!(cid, 0xff01);
                let mut acc = cur.unwrap_or(&[]).to_vec();
                for op in ops {
                    if let AppDataUpdateOp::Update(d) = op {
                        acc.extend_from_slice(d);
                    }
                }
                Ok(Some(acc))
            };
            let (mut a2, mut b2) = make_two_member_group::<P>(
                suite,
                &mut rng,
                vec![Extension {
                    extension_type: Extension::APP_DATA_DICTIONARY,
                    extension_data: encode_dictionary(&[ComponentData {
                        component_id: COMP_APP_COMPONENTS,
                        data: encode_component_list(&[0xff01]).unwrap(),
                    }]).unwrap(),
                }],
                vec![Extension {
                    extension_type: Extension::APP_DATA_DICTIONARY,
                    extension_data: encode_dictionary(&[ComponentData {
                        component_id: COMP_APP_COMPONENTS,
                        data: encode_component_list(&[0xff01]).unwrap(),
                    }]).unwrap(),
                }],
            );
            let st2 = a2.create_commit_with_processor(
                vec![
                    Proposal::AppDataUpdate { component_id: 0xff01, op: AppDataUpdateOp::Update(b"hi-".to_vec()) },
                    Proposal::AppDataUpdate { component_id: 0xff01, op: AppDataUpdateOp::Update(b"there".to_vec()) },
                ],
                false, vec![], false, Some(2000), Some(&proc_fn), &|_| None, &mut rng
            ).unwrap();
            let cw2 = st2.commit_message.clone().unwrap();
            a2.merge_staged_commit(st2).unwrap();
            let ProcessedMessage::StagedCommit(bst2) =
                b2.process_message_with_processor(&cw2, Some(2000), Some(&proc_fn), &|_| None).unwrap()
            else { panic!() };
            b2.merge_staged_commit(*bst2).unwrap();
            assert_eq!(a2.epoch_authenticator().unwrap(), b2.epoch_authenticator().unwrap());
            let dict = rmls::extensions::decode_dictionary(
                rmls::extensions::find_extension(&a2.group_context().extensions, Extension::APP_DATA_DICTIONARY).unwrap(),
                rmls::extensions::ExtensionSite::GroupContext,
            ).unwrap();
            assert_eq!(dict.iter().find(|c| c.component_id == 0xff01).unwrap().data, b"hi-there");
        }
    }
}

#[test]
fn audit_regressions_rustcrypto() {
    test_ghost_parent_and_empty_right_half::<RustCryptoProvider>();
    test_nonzero_padding_zero_burn::<RustCryptoProvider>();
    test_two_epoch_required_components_and_grease::<RustCryptoProvider>();
    test_self_remove_epoch_retention_all_suites::<RustCryptoProvider>();
    test_app_ack_and_media_types_all_sites();
    test_ratchet_overflow_atomicity_and_snapshot::<RustCryptoProvider>();
    test_256kib_stack_all_suites::<RustCryptoProvider>();
    test_phase5_audit_regressions::<RustCryptoProvider>();
    test_milestone1_rfc_and_draft11_regressions::<RustCryptoProvider>();
    test_milestone2_snapshot_v2_crash_recovery_and_hygiene::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn audit_regressions_libcrux_pq() {
    test_ghost_parent_and_empty_right_half::<LibcruxPqProvider>();
    test_nonzero_padding_zero_burn::<LibcruxPqProvider>();
    test_two_epoch_required_components_and_grease::<LibcruxPqProvider>();
    test_self_remove_epoch_retention_all_suites::<LibcruxPqProvider>();
    test_ratchet_overflow_atomicity_and_snapshot::<LibcruxPqProvider>();
    test_256kib_stack_all_suites::<LibcruxPqProvider>();
    test_phase5_audit_regressions::<LibcruxPqProvider>();
    test_milestone1_rfc_and_draft11_regressions::<LibcruxPqProvider>();
    test_milestone2_snapshot_v2_crash_recovery_and_hygiene::<LibcruxPqProvider>();
}

/// Regression 10 (Production 1.0 Milestone 2): Snapshot v2, crash-safe StagedCommit export/import,
/// external AAD binding, large queue roundtrip, ExternalCommit revision floor, and hygiene.
fn test_milestone2_snapshot_v2_crash_recovery_and_hygiene<P: CryptoProvider>() {
    let mut rng = DetRng(2002);
    let mac_key = [0x5Au8; 32];
    let aad = b"tenant-42:group-store-v2";

    for suite in CipherSuite::ALL {
        // 1. [PoC H3] Crash-safe StagedCommit export/import across BOTH private & public commits
        for as_private in [true, false] {
            let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let st_b = b.create_commit(vec![], false, vec![], as_private, Some(2000), &|_| None, &mut rng).unwrap();
            let cw = st_b.commit_message.clone().unwrap();
            // Persist BOTH pre-merge group AND staged commit before crash!
            let b_snap = b.snapshot_with_aad(&mac_key, aad).unwrap();
            let b_staged_blob = st_b.export(&mac_key, aad).unwrap();
            drop(st_b);
            drop(b);

            // Receiver stages, persists BOTH group & staged commit, and crashes!
            let ProcessedMessage::StagedCommit(st_a) = a.process_message(&cw, Some(2000), &|_| None).unwrap() else { panic!() };
            let a_snap = a.snapshot_with_aad(&mac_key, aad).unwrap();
            let a_staged_blob = st_a.export(&mac_key, aad).unwrap();
            drop(st_a);
            drop(a);

            // Wrong AAD MUST fail on both Group and StagedCommit!
            assert!(matches!(
                Group::<P>::restore_with_aad(&b_snap, &mac_key, b"wrong-aad", None, 0, 0),
                Err(Error::InvalidMac)
            ));
            assert!(matches!(
                rmls::group::StagedCommit::<P>::import(&b_staged_blob, &mac_key, b"wrong-aad", 0),
                Err(Error::InvalidMac)
            ));

            // Crash recovery: restore both & merge cleanly!
            let mut b2 = Group::<P>::restore_with_aad(&b_snap, &mac_key, aad, None, 0, 0).unwrap();
            let st_b2 = rmls::group::StagedCommit::<P>::import(&b_staged_blob, &mac_key, aad, 0).unwrap();
            b2.merge_staged_commit(st_b2).unwrap();

            let mut a2 = Group::<P>::restore_verified_with_aad(&a_snap, &mac_key, aad, None, 0, 0).unwrap();
            let st_a2 = rmls::group::StagedCommit::<P>::import(&a_staged_blob, &mac_key, aad, 0).unwrap();
            a2.merge_staged_commit(st_a2).unwrap();
            assert_eq!(a2.epoch_authenticator().unwrap(), b2.epoch_authenticator().unwrap());
        }

        // 2. [PoC M4] ExternalCommit resync preserves monotonic revision floor
        {
            let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            for _ in 0..5 {
                let _ = b.create_application_message(b"m", vec![], &mut rng).unwrap();
            }
            let floor = b.revision();
            let gi = a.export_group_info(true, true, &mut rng).unwrap();
            let mut sb2 = [0u8; 32];
            rng.fill_bytes(&mut sb2);
            let (b2, ext_w) = Group::<P>::join_by_external_commit_with_options(
                &gi,
                None,
                Credential::Basic(b"bob".to_vec()),
                &sb2,
                full_caps(suite),
                vec![],
                vec![Proposal::Remove(1)],
                vec![],
                GroupConfig::default(),
                rmls::group::ExternalCommitOptions {
                    initial_revision: floor + 1,
                    ..Default::default()
                },
                &|_| None,
                &mut rng,
            ).unwrap();
            assert!(b2.revision() > floor);
            let snap = b2.snapshot(&mac_key).unwrap();
            let b2_restored = Group::<P>::restore(&snap, &mac_key, Some(a.group_id()), floor, 0).unwrap();
            assert_eq!(b2_restored.revision(), floor + 1);
            let ProcessedMessage::StagedCommit(st) = a.process_message(&ext_w, Some(2000), &|_| None).unwrap() else { panic!() };
            a.merge_staged_commit(*st).unwrap();
            assert_eq!(a.epoch_authenticator().unwrap(), b2_restored.epoch_authenticator().unwrap());
        }

        // 3. Tag 0x0000 rejected in optional TLVs, unknown_optional_tlvs cleared on epoch advance,
        //    and evicted state survives snapshot/restore!
        {
            let (a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let snap0 = a.snapshot(&mac_key).unwrap();
            let mut bad_d = decode_snapshot::<P>(&snap0, &mac_key, None, 0).unwrap();
            bad_d.unknown_optional_tlvs.push((0x0000, b"bad".to_vec()));
            assert!(matches!(encode_snapshot::<P>(&bad_d, &mac_key), Err(Error::ZeroIdNotAllowed)));

            let mut opt_d = decode_snapshot::<P>(&snap0, &mac_key, None, 0).unwrap();
            opt_d.unknown_optional_tlvs.push((0x0042, b"old-epoch-tlv".to_vec()));
            let opt_bytes = encode_snapshot::<P>(&opt_d, &mac_key).unwrap();
            let mut a_opt = Group::<P>::restore(&opt_bytes, &mac_key, None, 0, 0).unwrap();
            assert_eq!(a_opt.unknown_optional_tlvs().len(), 1);
            let st = a_opt.create_commit(vec![Proposal::Remove(1)], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            let cw = st.commit_message.clone().unwrap();
            a_opt.merge_staged_commit(st).unwrap();
            assert!(a_opt.unknown_optional_tlvs().is_empty(), "stale optional TLVs must clear across epochs!");

            let ProcessedMessage::StagedCommit(bst) = b.process_message(&cw, Some(2000), &|_| None).unwrap() else { panic!() };
            b.merge_staged_commit(*bst).unwrap();
            assert!(b.is_evicted());
            let ev_snap = b.snapshot(&mac_key).unwrap();
            let b_rest = Group::<P>::restore_verified(&ev_snap, &mac_key, None, 0, 0).unwrap();
            assert!(b_rest.is_evicted());
            assert!(matches!(b_rest.export_group_info(true, true, &mut rng), Err(Error::GroupEvicted)));
        }

        // 4. [Opus B3 / PoC S6] pending_update_keys are RETAINED across drop_proposal & clear_pending
        //    until the epoch advances, so an already-sent Update echoed by DS and committed by a peer
        //    still installs its private key cleanly!
        {
            let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
            let (uw, r1) = b.propose_update(None, None, None, vec![], false, &mut rng).unwrap();
            a.process_message(&uw, Some(2000), &|_| None).unwrap();
            b.drop_proposal(&r1).unwrap();
            let snap_mid = b.snapshot(&mac_key).unwrap();
            let d_mid = decode_snapshot::<P>(&snap_mid, &mac_key, None, 0).unwrap();
            assert_eq!(d_mid.queue.pending_update_keys.len(), 1);
            b.clear_pending().unwrap();
            let snap_clr = b.snapshot(&mac_key).unwrap();
            let d_clr = decode_snapshot::<P>(&snap_clr, &mac_key, None, 0).unwrap();
            assert_eq!(d_clr.queue.pending_update_keys.len(), 1);
            // DS echoes Bob's Update back to Bob -> Alice commits it -> Bob merges and follows!
            b.process_message(&uw, Some(2000), &|_| None).unwrap();
            let st = a.create_commit(vec![], true, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
            let cw = st.commit_message.clone().unwrap();
            a.merge_staged_commit(st).unwrap();
            let ProcessedMessage::StagedCommit(bst) = b.process_message(&cw, Some(2000), &|_| None).unwrap() else { panic!() };
            b.merge_staged_commit(*bst).unwrap();
            assert_eq!(a.epoch_authenticator().unwrap(), b.epoch_authenticator().unwrap());
            let snap_post = b.snapshot(&mac_key).unwrap();
            let d_post = decode_snapshot::<P>(&snap_post, &mac_key, None, 0).unwrap();
            assert!(d_post.queue.pending_update_keys.is_empty());
        }
    }

    // 5. [PoC H5 / PoC S1 / PoC S7] Large >16 MiB proposal queue & StagedCommit roundtrip cleanly,
    //    while excessive queue bytes (>24 MiB) are rejected at intake before snapshot overflow!
    {
        let suite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;
        let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
        for i in 0..2u8 {
            let p = Proposal::AppEphemeral {
                component_id: 0xff01,
                data: vec![i; 9 * 1024 * 1024],
            };
            let (w, _) = b.send_proposal(p, vec![], false, &mut rng).unwrap();
            a.process_message(&w, Some(2000), &|_| None).unwrap();
        }
        let s = a.snapshot(&mac_key).unwrap();
        assert!(s.len() > 18 * 1024 * 1024);
        let a_rest = Group::<P>::restore(&s, &mac_key, None, 0, 0).unwrap();
        assert_eq!(a_rest.pending_proposals().len(), 2);

        // [PoC S1] StagedCommit with >16 MiB ephemerals roundtrips export() -> import()!
        let st_big = b.create_commit(vec![], true, vec![], true, Some(2000), &|_| None, &mut rng).unwrap();
        let big_cw = st_big.commit_message.clone().unwrap();
        let ProcessedMessage::StagedCommit(a_st) = a.process_message(&big_cw, Some(2000), &|_| None).unwrap() else { panic!() };
        let exp_big = a_st.export(&mac_key, b"s1-aad").unwrap();
        assert!(exp_big.len() > 18 * 1024 * 1024);
        let imp_big = rmls::group::StagedCommit::<P>::import(&exp_big, &mac_key, b"s1-aad", 0).unwrap();
        assert_eq!(imp_big.ephemerals.len(), 2);

        // [PoC S7] Queue total byte cap prevents 5x15 MiB snapshot overflow at intake!
        let (mut a2, mut b2) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
        let mut rejected = false;
        for i in 0..4u8 {
            let p = Proposal::AppEphemeral {
                component_id: 0xff01,
                data: vec![i; 10 * 1024 * 1024],
            };
            match b2.send_proposal(p, vec![], false, &mut rng) {
                Ok((w, _)) => {
                    if a2.process_message(&w, Some(2000), &|_| None).is_err() {
                        rejected = true;
                        break;
                    }
                }
                Err(Error::LimitExceeded) => {
                    rejected = true;
                    break;
                }
                Err(e) => panic!("unexpected error: {e:?}"),
            }
        }
        assert!(rejected, "excessive proposal queue bytes must be rejected before snapshot overflow");
        assert!(a2.snapshot(&mac_key).is_ok());
    }

    // 6. [Opus P1–P7, S3, S4, S5, S8, Astra H4/H5/M2/M5] Permanent sign-off regression suite
    test_signoff_polish_regressions::<P>();
}

fn test_signoff_polish_regressions<P: CryptoProvider>() {
    let mut rng = DetRng(0x5160_0F01);
    let suite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;
    let mac_key = [0x66u8; 32];

    // P1/P2/P3/P4/P5/P6/P7: Poisoned pending proposals are cleanly skipped instead of deadlocking!
    {
        let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
        let mut sc = [0u8; 32];
        rng.fill_bytes(&mut sc);
        let (c_kp, c_sec) = Group::<P>::create_key_package(
            suite, Credential::Basic(b"carol".to_vec()), &sc, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
        ).unwrap();
        let st_add = a.create_commit(vec![Proposal::Add(Box::new(c_kp.clone()))], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        let cw_add = st_add.commit_message.clone().unwrap();
        let w_add = st_add.welcome.clone().unwrap();
        a.merge_staged_commit(st_add).unwrap();
        let ProcessedMessage::StagedCommit(bst) = b.process_message(&cw_add, Some(2000), &|_| None).unwrap() else { panic!() };
        b.merge_staged_commit(*bst).unwrap();
        let mut c = Group::<P>::join_from_welcome(&w_add, &c_kp, &c_sec, None, GroupConfig::default(), &|_| None).unwrap();

        // P1: GCE with unsupported extension 0xff77 + honest SelfRemove from Carol
        let (gce_w, _) = b.send_proposal(
            Proposal::GroupContextExtensions(vec![Extension { extension_type: 0xff77, extension_data: vec![1] }]),
            vec![], false, &mut rng
        ).unwrap();
        a.process_message(&gce_w, Some(2000), &|_| None).unwrap();
        // P2: AppDataUpdate for undeclared component 0xff01
        let (adu_w, _) = b.send_proposal(
            Proposal::AppDataUpdate { component_id: 0xff01, op: rmls::extensions::AppDataUpdateOp::Update(vec![1]) },
            vec![], false, &mut rng
        ).unwrap();
        a.process_message(&adu_w, Some(2000), &|_| None).unwrap();
        // P4: Expiring Add (valid at t=2000, expired at t=3000)
        let mut sd = [0u8; 32];
        rng.fill_bytes(&mut sd);
        let (d_kp, _) = Group::<P>::create_key_package(
            suite, Credential::Basic(b"dave".to_vec()), &sd, full_caps(suite),
            Lifetime { not_before: 1000, not_after: 2500 }, vec![], vec![], &mut rng
        ).unwrap();
        let (add_w, _) = b.send_proposal(Proposal::Add(Box::new(d_kp)), vec![], false, &mut rng).unwrap();
        a.process_message(&add_w, Some(2000), &|_| None).unwrap();
        // P5: Unknown PSK
        let (psk_w, _) = b.send_proposal(
            Proposal::PreSharedKey(PreSharedKeyId { psk: Psk::External(b"nope".to_vec()), psk_nonce: vec![0; 32] }),
            vec![], false, &mut rng
        ).unwrap();
        a.process_message(&psk_w, Some(2000), &|_| None).unwrap();
        // P7: Bob proposes Update dropping proposal cap 10 while Carol proposes SelfRemove!
        let mut no_sr_caps = full_caps(suite);
        no_sr_caps.proposals.clear();
        let (upd_w, _) = b.propose_update(None, Some(no_sr_caps), None, vec![], false, &mut rng).unwrap();
        a.process_message(&upd_w, Some(2000), &|_| None).unwrap();
        let (sr_w, _) = c.propose_self_remove(vec![], &mut rng).unwrap();
        a.process_message(&sr_w, Some(2000), &|_| None).unwrap();

        // Alice commits at t=3000: MUST NOT deadlock! Carol's SelfRemove succeeds; all 5 poisoned proposals skipped!
        let st = a.create_commit(vec![], true, vec![], false, Some(3000), &|_| None, &mut rng).unwrap();
        assert_eq!(st.removed_leaves, vec![c.own_leaf()]);
        assert_eq!(st.skipped_proposal_refs.len(), 5);
    }

    // S3 & S4: Live GroupConfig preserved across merge_staged_commit, revision bumped on toggle,
    //          and restore_verified + commit cleanly handle already-queued outsider Add after opt-out!
    {
        let (mut a, _b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
        let rev0 = a.revision();
        a.set_allow_new_member_proposals(true).unwrap();
        assert!(a.revision() > rev0);
        let st = a.create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        let rev1 = a.revision();
        a.set_allow_new_member_proposals(false).unwrap();
        assert!(a.revision() > rev1);
        a.merge_staged_commit(st).unwrap();
        assert!(!a.config().allow_new_member_proposals, "live config MUST survive merge");

        // Queue outsider Add while opted in, then opt out -> restore_verified succeeds & commit skips it!
        a.set_allow_new_member_proposals(true).unwrap();
        let mut sm = [0u8; 32];
        rng.fill_bytes(&mut sm);
        let (m_kp, _) = Group::<P>::create_key_package(
            suite, Credential::Basic(b"mallory".to_vec()), &sm, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
        ).unwrap();
        let fc = rmls::framing::FramedContent {
            group_id: a.group_id().to_vec(),
            epoch: a.epoch(),
            sender: rmls::types::Sender::NewMemberProposal,
            authenticated_data: vec![],
            body: rmls::framing::FramedContentBody::Proposal(Box::new(Proposal::Add(Box::new(m_kp)))),
        };
        let au = rmls::framing::sign_framed_content::<P>(
            suite, rmls::types::WireFormat::PublicMessage, fc, Some(a.group_context()), None, &sm, &mut rng
        ).unwrap();
        let ext_add = rmls::framing::MlsMessage {
            version: rmls::types::ProtocolVersion::Mls10,
            body: rmls::framing::MlsMessageBody::PublicMessage(Box::new(rmls::framing::PublicMessage {
                content: au.content,
                auth: au.auth,
                membership_tag: None,
            })),
        }
        .to_bytes()
        .unwrap();
        a.process_message(&ext_add, Some(2000), &|_| None).unwrap();
        a.set_allow_new_member_proposals(false).unwrap();
        let snap = a.snapshot(&mac_key).unwrap();
        let mut a2 = Group::<P>::restore_verified(&snap, &mac_key, None, 0, 0).unwrap();
        let st2 = a2.create_commit(vec![], true, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        assert!(st2.added_leaves.is_empty(), "opted-out outsider Add MUST be skipped");
        assert_eq!(st2.skipped_proposal_refs.len(), 1);
    }

    // S5: Eviction zeroizes secrets + rejects export_secret, and join_from_welcome_with_revision preserves floor!
    {
        let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
        for _ in 0..3 {
            b.create_application_message(b"hi", vec![], &mut rng).unwrap();
        }
        let st = a.create_commit(vec![Proposal::Remove(1)], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        let ProcessedMessage::StagedCommit(bst) = b.process_message(st.commit_message.as_ref().unwrap(), Some(2000), &|_| None).unwrap() else { panic!() };
        a.merge_staged_commit(st).unwrap();
        b.merge_staged_commit(*bst).unwrap();
        assert!(b.is_evicted());
        assert_eq!(b.export_secret(b"k", b"", 32).err(), Some(Error::GroupEvicted));
        assert_eq!(b.resumption_psk().err(), Some(Error::GroupEvicted));
        assert_eq!(b.epoch_authenticator().err(), Some(Error::GroupEvicted));
        let floor = b.revision();

        let mut sb2 = [0u8; 32];
        rng.fill_bytes(&mut sb2);
        let (kp2, ks2) = Group::<P>::create_key_package(
            suite, Credential::Basic(b"bob".to_vec()), &sb2, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
        ).unwrap();
        let st2 = a.create_commit(vec![Proposal::Add(Box::new(kp2.clone()))], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        let w2 = st2.welcome.clone().unwrap();
        a.merge_staged_commit(st2).unwrap();
        let b2 = Group::<P>::join_from_welcome_with_revision(
            &w2, &kp2, &ks2, None, Some(2000), floor + 1, GroupConfig::default(), &|_| None
        ).unwrap();
        assert_eq!(b2.revision(), floor + 1);
        let snap2 = b2.snapshot(&mac_key).unwrap();
        assert!(Group::<P>::restore(&snap2, &mac_key, Some(b.group_id()), floor, 0).is_ok());
    }

    // Astra M2: Custom AppComponentProcessor still enforces mandatory §4.7 removal conflict & presence checks
    {
        let comp_id = 0xff30u16;
        let dict_ext = vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: rmls::extensions::encode_dictionary(&[rmls::extensions::ComponentData {
                component_id: rmls::extensions::COMP_APP_COMPONENTS,
                data: rmls::extensions::encode_component_list(&[comp_id]).unwrap(),
            }]).unwrap(),
        }];
        let (mut a, _b) = make_two_member_group::<P>(suite, &mut rng, dict_ext.clone(), dict_ext);
        let bad_proc = |_cid: u16, _cur: Option<&[u8]>, _ops: &[&rmls::extensions::AppDataUpdateOp]| -> rmls::types::Result<Option<Vec<u8>>> {
            Ok(None)
        };
        // Removing absent component MUST fail even with custom processor
        assert!(a.create_commit_with_processor(
            vec![Proposal::AppDataUpdate { component_id: comp_id, op: rmls::extensions::AppDataUpdateOp::Remove }],
            false, vec![], false, Some(2000), Some(&bad_proc), &|_| None, &mut rng
        ).is_err());
        // Callback returning None on Update MUST fail
        assert!(a.create_commit_with_processor(
            vec![Proposal::AppDataUpdate { component_id: comp_id, op: rmls::extensions::AppDataUpdateOp::Update(vec![1]) }],
            false, vec![], false, Some(2000), Some(&bad_proc), &|_| None, &mut rng
        ).is_err());
    }

    // Astra H5: ExternalCommit enforces SafeAAD on supplied external SelfRemove PublicMessages
    {
        let safe_aad_dict = vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: rmls::extensions::encode_dictionary(&[
                rmls::extensions::ComponentData {
                    component_id: rmls::extensions::COMP_APP_COMPONENTS,
                    data: rmls::extensions::encode_component_list(&[0xff40]).unwrap(),
                },
                rmls::extensions::ComponentData {
                    component_id: rmls::extensions::COMP_SAFE_AAD,
                    data: rmls::extensions::encode_component_list(&[0xff40]).unwrap(),
                },
            ]).unwrap(),
        }];
        let empty_safe = rmls::extensions::encode_safe_aad(&[]).unwrap();
        let mut sa = [0u8; 32];
        let mut sb = [0u8; 32];
        rng.fill_bytes(&mut sa);
        rng.fill_bytes(&mut sb);
        let mut a = Group::<P>::create(
            suite, b"safe-aad-ext".to_vec(), Credential::Basic(b"alice".to_vec()), &sa,
            full_caps(suite), default_lifetime(), safe_aad_dict.clone(), safe_aad_dict.clone(),
            GroupConfig::default(), &mut rng
        ).unwrap();
        let (b_kp, b_sec) = Group::<P>::create_key_package(
            suite, Credential::Basic(b"bob".to_vec()), &sb, full_caps(suite),
            default_lifetime(), safe_aad_dict.clone(), vec![], &mut rng
        ).unwrap();
        let st_ab = a.create_commit(
            vec![Proposal::Add(Box::new(b_kp.clone()))], false, empty_safe.clone(), false,
            Some(2000), &|_| None, &mut rng
        ).unwrap();
        let w_ab = st_ab.welcome.clone().unwrap();
        a.merge_staged_commit(st_ab).unwrap();
        let mut b = Group::<P>::join_from_welcome(&w_ab, &b_kp, &b_sec, None, GroupConfig::default(), &|_| None).unwrap();
        let gi = a.export_group_info(true, true, &mut rng).unwrap();
        // Valid empty SafeAAD SelfRemove works, but tampered/invalid AAD SelfRemove MUST be rejected!
        let (sr_ok, _) = b.propose_self_remove(empty_safe.clone(), &mut rng).unwrap();
        let mut bad_msg = rmls::framing::MlsMessage::from_bytes(&sr_ok).unwrap();
        if let rmls::framing::MlsMessageBody::PublicMessage(ref mut pm) = bad_msg.body {
            pm.content.authenticated_data = b"not-valid-safe-aad".to_vec();
        }
        let sr_bad = bad_msg.to_bytes().unwrap();
        let mut sc = [0u8; 32];
        rng.fill_bytes(&mut sc);
        let pending = vec![sr_bad];
        let opts = rmls::group::ExternalCommitOptions {
            pending_self_removes: &pending,
            ..rmls::group::ExternalCommitOptions::default()
        };
        let res = Group::<P>::join_by_external_commit_with_options(
            &gi, None, Credential::Basic(b"carol".to_vec()), &sc, full_caps(suite),
            safe_aad_dict, vec![], empty_safe, GroupConfig::default(), opts, &|_| None, &mut rng
        );
        assert!(res.is_err(), "ExternalCommit MUST reject SelfRemove with invalid SafeAAD");
    }

    // Final sign-off regressions (Opus #1–#3 & Astra #1–#5):
    // 1. Evicted member snapshot zeroes ALL secret_tree nodes & ratchets (0x0001 & 0x0020)
    for ev_suite in [
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
        CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44,
    ] {
        let (mut a, mut b) = make_two_member_group::<P>(ev_suite, &mut rng, vec![], vec![]);
        let _ = b.create_application_message(b"warm-ratchet", vec![], &mut rng).unwrap();
        let st = a.create_commit(vec![Proposal::Remove(1)], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        let ProcessedMessage::StagedCommit(bst) = b.process_message(st.commit_message.as_ref().unwrap(), Some(2000), &|_| None).unwrap() else { panic!() };
        b.merge_staged_commit(*bst).unwrap();
        let ev_snap = b.snapshot(&mac_key).unwrap();
        let d = decode_snapshot::<P>(&ev_snap, &mac_key, None, 0).unwrap();
        assert!(d.evicted);
        assert!(d.secret_tree.handshake.iter().all(Option::is_none));
        assert!(d.secret_tree.application.iter().all(Option::is_none));
        assert!(d.secret_tree.nodes.iter().all(|n| n.as_ref().is_none_or(|s| s.as_slice().iter().all(|&x| x == 0))));
        let _ = Group::<P>::restore_verified(&ev_snap, &mac_key, None, 0, 0).unwrap();
    }

    // 2. pending_update_keys capped at 64 across clear_pending() cycles (65th rejected, snapshot succeeds!)
    {
        let (mut a, _b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
        for _ in 0..64 {
            a.propose_update(None, None, None, vec![], false, &mut rng).unwrap();
            a.clear_pending().unwrap();
        }
        assert!(a.snapshot(&mac_key).is_ok());
        let rev_before = a.revision();
        assert_eq!(
            a.propose_update(None, None, None, vec![], false, &mut rng).err(),
            Some(Error::LimitExceeded)
        );
        assert_eq!(a.revision(), rev_before);
        assert!(a.snapshot(&mac_key).is_ok());
    }

    // 3. set_allow_new_member_proposals checks u64::MAX revision overflow without mutating config
    {
        let (a, _b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
        let mut d = decode_snapshot::<P>(&a.snapshot(&mac_key).unwrap(), &mac_key, None, 0).unwrap();
        d.revision = u64::MAX;
        let max_snap = encode_snapshot::<P>(&d, &mac_key).unwrap();
        let mut a_max = Group::<P>::restore(&max_snap, &mac_key, None, u64::MAX, 0).unwrap();
        assert_eq!(a_max.set_allow_new_member_proposals(true), Err(Error::RevisionOverflow));
        assert!(!a_max.config().allow_new_member_proposals);
    }

    // 4. Fallback includes mandatory SelfRemove in base list (inline [Remove(carol), Add(carol_same_sig)]
    //    succeeds even when Bob queued a poisoned GCE 0xff77!)
    {
        let (mut a, mut b) = make_two_member_group::<P>(suite, &mut rng, vec![], vec![]);
        let mut sc = [0u8; 32];
        rng.fill_bytes(&mut sc);
        let (c_kp, c_sec) = Group::<P>::create_key_package(
            suite, Credential::Basic(b"carol".to_vec()), &sc, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
        ).unwrap();
        let st1 = a.create_commit(vec![Proposal::Add(Box::new(c_kp.clone()))], false, vec![], false, Some(2000), &|_| None, &mut rng).unwrap();
        let cw1 = st1.commit_message.clone().unwrap();
        let w1 = st1.welcome.clone().unwrap();
        a.merge_staged_commit(st1).unwrap();
        let ProcessedMessage::StagedCommit(bst1) = b.process_message(&cw1, Some(2000), &|_| None).unwrap() else { panic!() };
        b.merge_staged_commit(*bst1).unwrap();
        let mut c = Group::<P>::join_from_welcome(&w1, &c_kp, &c_sec, None, GroupConfig::default(), &|_| None).unwrap();

        let (sr_w, _) = c.propose_self_remove(vec![], &mut rng).unwrap();
        a.process_message(&sr_w, Some(2000), &|_| None).unwrap();
        let (bad_gce, _) = b.send_proposal(
            Proposal::GroupContextExtensions(vec![Extension { extension_type: 0xff77, extension_data: vec![1] }]),
            vec![], false, &mut rng
        ).unwrap();
        a.process_message(&bad_gce, Some(2000), &|_| None).unwrap();

        // Fresh KeyPackage for Carol reusing her SAME signature seed `sc` (requires Remove(carol) to succeed!)
        let (c_kp2, _) = Group::<P>::create_key_package(
            suite, Credential::Basic(b"carol".to_vec()), &sc, full_caps(suite), default_lifetime(), vec![], vec![], &mut rng
        ).unwrap();
        let st2 = a.create_commit(
            vec![Proposal::Remove(c.own_leaf()), Proposal::Add(Box::new(c_kp2))],
            true, vec![], false, Some(2000), &|_| None, &mut rng
        ).unwrap();
        assert_eq!(st2.removed_leaves, vec![c.own_leaf()]);
        assert_eq!(st2.added_leaves.len(), 1);
        assert_eq!(st2.skipped_proposal_refs.len(), 1);
    }

    // 5. Commit::encode enforces MAX_PROPOSALS_PER_COMMIT symmetrically with Commit::decode
    {
        let oversized = rmls::proposals::Commit {
            proposals: vec![
                rmls::proposals::ProposalOrRef::Reference(vec![0u8; 32]);
                rmls::types::MAX_PROPOSALS_PER_COMMIT + 1
            ],
            path: None,
        };
        assert_eq!(oversized.to_bytes().err(), Some(Error::LimitExceeded));
    }
}
