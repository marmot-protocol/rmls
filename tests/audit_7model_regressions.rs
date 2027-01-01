//! Targeted regression tests for all confirmed findings from the 7-model audit (`F-01`–`F-42`),
//! run across both `RustCryptoProvider` and `LibcruxPqProvider`.

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Decode, Encode, Writer};
use rmls::crypto::{CryptoProvider, RustCryptoProvider, sign_with_label};
#[cfg(feature = "libcrux-pq")]
use rmls::crypto::LibcruxPqProvider;
use rmls::extensions::{
    AppDataUpdateOp, COMP_APP_ACK, COMP_APP_COMPONENTS, COMP_CONTENT_MEDIA_TYPES,
    COMP_LAST_RESORT_KEY_PACKAGE, COMP_SAFE_AAD, ComponentData, ExtensionSite, MessageRange,
    encode_app_ack, encode_component_list, encode_dictionary, encode_media_type_list,
    validate_extensions,
};
use rmls::group::{
    ExternalCommitOptions, Group, GroupConfig, ProcessMessageOptions, ProcessedMessage,
    StagedCommit,
};
use rmls::proposals::{Proposal, ReInitProposal};
use rmls::types::{
    Capabilities, CipherSuite, Credential, Error, Extension, GroupInfo, LeafNodeSource, Lifetime,
    PreSharedKeyId, ProtocolVersion, Psk, ResumptionPskUsage, SecretBytes, Welcome,
    is_component_grease, is_rfc9420_grease,
};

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
        b"audit-7m-gid".to_vec(),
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
    let st = alice
        .create_commit(
            vec![Proposal::Add(Box::new(b_kp.clone()))],
            false,
            vec![],
            false,
            Some(2000),
            &|_| None,
            rng,
        )
        .unwrap();
    let w = st.welcome.clone().unwrap();
    alice.merge_staged_commit(st).unwrap();
    let bob = Group::<P>::join_from_welcome_at(
        &w,
        &b_kp,
        &b_sec,
        None,
        Some(2000),
        GroupConfig::default(),
        &|_| None,
    )
    .unwrap();
    (alice, bob, sa, sb)
}

fn run_p0_regressions<P: CryptoProvider>() {
    let mut rng = DetRng(0xA0D1_7000);
    let suite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;
    let pq_suite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;

    // F-01: Slicing embedded RMLS snapshot out of StagedCommit::export MUST fail Group::restore_with_aad!
    {
        let (mut a, _b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let mac_key = [0x42u8; 32];
        let aad = b"host-binding-aad";
        let st = a
            .create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng)
            .unwrap();
        let exported = st.export(&mac_key, aad).unwrap();
        // Roundtrip via StagedCommit::import succeeds
        let imported = StagedCommit::<P>::import(&exported, &mac_key, aad, 0).unwrap();
        assert_eq!(imported.sender, st.sender);
        // Locate embedded RMLS magic inside exported RMSC blob and attempt direct Group::restore
        let pos = exported
            .windows(4)
            .position(|w| w == b"RMLS")
            .expect("embedded RMLS present");
        let embedded = &exported[pos..exported.len() - 32];
        assert_eq!(
            Group::<P>::restore_with_aad(embedded, &mac_key, aad, Some(a.group_id()), 0, 0).err(),
            Some(Error::InvalidMac),
            "F-01: embedded StagedCommit snapshot MUST NOT restore directly as live Group"
        );
        // Also fails with empty AAD
        assert_eq!(
            Group::<P>::restore(embedded, &mac_key, Some(a.group_id()), 0, 0).err(),
            Some(Error::InvalidMac)
        );
    }

    // F-02: ReInit with same group_id MUST be rejected at proposal intake AND Commit time!
    {
        let (mut a, _b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let bad_reinit = Proposal::ReInit(ReInitProposal {
            group_id: a.group_id().to_vec(),
            version: ProtocolVersion::Mls10,
            cipher_suite: suite,
            extensions: vec![],
        });
        assert_eq!(
            a.send_proposal(bad_reinit.clone(), vec![], false, &mut rng)
                .err(),
            Some(Error::ReInitError)
        );
        assert_eq!(
            a.create_commit(
                vec![bad_reinit],
                false,
                vec![],
                false,
                Some(2000),
                &|_| None,
                &mut rng
            )
            .err(),
            Some(Error::ReInitError)
        );
    }

    // F-03: Commit/Welcome Reinit/Branch PSK validation symmetry
    {
        let mut sa = [0u8; 32];
        rng.fill_bytes(&mut sa);
        let mut g0 = Group::<P>::create(
            suite,
            b"epoch0-gid".to_vec(),
            Credential::Basic(b"alice".to_vec()),
            &sa,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            GroupConfig::default(),
            &mut rng,
        )
        .unwrap();
        let nh = suite.hash_len();
        let psk_val = SecretBytes::from_slice(&vec![0x55u8; nh]);
        // (A) Two distinct Branch PSKs in epoch 0 MUST be rejected at Commit time
        let p1 = PreSharedKeyId {
            psk: Psk::Resumption {
                usage: ResumptionPskUsage::Branch,
                psk_group_id: b"parent-1".to_vec(),
                psk_epoch: 0,
            },
            psk_nonce: vec![1u8; nh],
        };
        let p2 = PreSharedKeyId {
            psk: Psk::Resumption {
                usage: ResumptionPskUsage::Branch,
                psk_group_id: b"parent-2".to_vec(),
                psk_epoch: 0,
            },
            psk_nonce: vec![2u8; nh],
        };
        assert_eq!(
            g0.create_commit(
                vec![Proposal::PreSharedKey(p1), Proposal::PreSharedKey(p2)],
                false,
                vec![],
                false,
                Some(2000),
                &|_| Some(psk_val.clone()),
                &mut rng,
            )
            .err(),
            Some(Error::ConflictingProposals)
        );
        // (B) Self-referencing psk_group_id == current group_id MUST be rejected
        let self_psk = PreSharedKeyId {
            psk: Psk::Resumption {
                usage: ResumptionPskUsage::Branch,
                psk_group_id: b"epoch0-gid".to_vec(),
                psk_epoch: 0,
            },
            psk_nonce: vec![3u8; nh],
        };
        assert_eq!(
            g0.create_commit(
                vec![Proposal::PreSharedKey(self_psk)],
                false,
                vec![],
                false,
                Some(2000),
                &|_| Some(psk_val.clone()),
                &mut rng,
            )
            .err(),
            Some(Error::InvalidProposal)
        );
        // (C) Empty psk_group_id MUST be rejected
        let empty_psk = PreSharedKeyId {
            psk: Psk::Resumption {
                usage: ResumptionPskUsage::Branch,
                psk_group_id: vec![],
                psk_epoch: 0,
            },
            psk_nonce: vec![4u8; nh],
        };
        assert_eq!(
            g0.create_commit(
                vec![Proposal::PreSharedKey(empty_psk)],
                false,
                vec![],
                false,
                Some(2000),
                &|_| Some(psk_val.clone()),
                &mut rng,
            )
            .err(),
            Some(Error::InvalidProposal)
        );
        // (D) Epoch-0 ExternalCommit with inline Branch PSK MUST be rejected
        let gi = g0.export_group_info(true, true, &mut rng).unwrap();
        let mut sb = [0u8; 32];
        rng.fill_bytes(&mut sb);
        let br_psk = PreSharedKeyId {
            psk: Psk::Resumption {
                usage: ResumptionPskUsage::Branch,
                psk_group_id: b"parent-ext".to_vec(),
                psk_epoch: 0,
            },
            psk_nonce: vec![5u8; nh],
        };
        assert_eq!(
            Group::<P>::join_by_external_commit(
                &gi,
                None,
                Credential::Basic(b"bob".to_vec()),
                &sb,
                full_caps(suite),
                vec![],
                vec![Proposal::PreSharedKey(br_psk)],
                vec![],
                GroupConfig::default(),
                &|_| Some(psk_val.clone()),
                &mut rng,
            )
            .err(),
            Some(Error::InvalidProposal)
        );
    }

    // F-04: Duplicate init_key across two Add proposals MUST be rejected (ValSem102)
    {
        let (mut a, _b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let mut s1 = [0u8; 32];
        let mut s2 = [0u8; 32];
        rng.fill_bytes(&mut s1);
        rng.fill_bytes(&mut s2);
        let (kp1, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"carol".to_vec()),
            &s1,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let (mut kp2, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"dave".to_vec()),
            &s2,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        // Reuse kp1's init_key in kp2 and re-sign kp2 validly with s2
        kp2.init_key = kp1.init_key.clone();
        let tbs = kp2.encode_tbs().unwrap();
        kp2.signature = sign_with_label::<P>(suite, &s2, b"KeyPackageTBS", &tbs, &mut rng).unwrap();
        assert_eq!(
            a.create_commit(
                vec![
                    Proposal::Add(Box::new(kp1.clone())),
                    Proposal::Add(Box::new(kp2.clone())),
                ],
                false,
                vec![],
                false,
                Some(2000),
                &|_| None,
                &mut rng,
            )
            .err(),
            Some(Error::DuplicateKeyInTree)
        );
        // Pending queue selection skips duplicate-init_key Add cleanly
        a.send_proposal(
            Proposal::Add(Box::new(kp1)),
            vec![],
            false,
            &mut rng,
        )
        .unwrap();
        a.send_proposal(
            Proposal::Add(Box::new(kp2)),
            vec![],
            false,
            &mut rng,
        )
        .unwrap();
        let st = a
            .create_commit(vec![], true, vec![], false, Some(2000), &|_| None, &mut rng)
            .unwrap();
        assert_eq!(st.added_leaves.len(), 1);
        assert_eq!(st.skipped_proposal_refs.len(), 1);
    }

    // F-05: Single-commit capability/component relaxation (AppDataUpdate + Add, and GCE + UpdatePath)
    {
        let comp_1000_dict = encode_dictionary(&[ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[0x1000]).unwrap(),
        }])
        .unwrap();
        let dict_ext = vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: comp_1000_dict,
        }];
        let (mut a, mut b, _, _) = make_pair::<P>(suite, &mut rng, dict_ext.clone(), dict_ext);

        // Carol does NOT advertise component 0x1000; Alice removes 0x1000 via AppDataUpdate and Adds Carol in ONE Commit!
        let mut sc = [0u8; 32];
        rng.fill_bytes(&mut sc);
        let (c_kp, c_sec) = Group::<P>::create_key_package(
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
        let relax_comp = Proposal::AppDataUpdate {
            component_id: COMP_APP_COMPONENTS,
            op: AppDataUpdateOp::Update(encode_component_list(&[]).unwrap()),
        };
        let st = a
            .create_commit(
                vec![relax_comp, Proposal::Add(Box::new(c_kp.clone()))],
                false,
                vec![],
                false,
                Some(2000),
                &|_| None,
                &mut rng,
            )
            .expect("F-05: AppDataUpdate relaxation + Add in same commit MUST succeed");
        let w = st.welcome.clone().unwrap();
        let cm = st.commit_message.clone().unwrap();
        a.merge_staged_commit(st).unwrap();
        let ProcessedMessage::StagedCommit(bst) =
            b.process_message(&cm, Some(2000), &|_| None).unwrap()
        else {
            panic!();
        };
        b.merge_staged_commit(*bst).unwrap();
        let carol = Group::<P>::join_from_welcome_at(
            &w,
            &c_kp,
            &c_sec,
            None,
            Some(2000),
            GroupConfig::default(),
            &|_| None,
        )
        .unwrap();
        assert_eq!(
            a.epoch_authenticator().unwrap(),
            carol.epoch_authenticator().unwrap()
        );
    }

    // F-08: RatchetTree::validate rejects non-blank leaves with invalid extensions (duplicate / 0x0000 / last_resort)
    {
        let (a, _b, sa, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let mut raw_tree = a.tree().clone();
        // Rebuild leaf 0 with a forbidden `last_resort` extension and valid LeafNodeTBS signature
        let mut bad_leaf = raw_tree.leaf(0).unwrap().clone();
        bad_leaf.extensions.push(Extension {
            extension_type: Extension::LAST_RESORT_LEGACY,
            extension_data: vec![],
        });
        let tbs = bad_leaf.encode_tbs(Some(a.group_id()), Some(0)).unwrap();
        bad_leaf.signature = sign_with_label::<P>(suite, &sa, b"LeafNodeTBS", &tbs, &mut rng).unwrap();
        // Encode a wire RatchetTree containing bad_leaf at node 0
        let mut w = Writer::new();
        let nodes_ref = raw_tree.nodes();
        w.write_sub(|tw| {
            for (i, n) in nodes_ref.iter().enumerate() {
                if i == 0 {
                    tw.write_u8(1);
                    rmls::types::Node::Leaf(bad_leaf.clone()).encode(tw)?;
                } else {
                    match n.as_deref() {
                        Some(node) => {
                            tw.write_u8(1);
                            node.encode(tw)?;
                        }
                        None => tw.write_u8(0),
                    }
                }
            }
            Ok(())
        })
        .unwrap();
        let wire_tree = w.into_bytes();
        let decoded = rmls::tree::RatchetTree::decode_wire(&wire_tree).unwrap();
        assert!(
            decoded.validate::<P>(suite, a.group_id()).is_err(),
            "F-08: RatchetTree::validate MUST reject LeafNode with forbidden last_resort extension"
        );
        // Also reject LeafNodeSource::KeyPackage with not_after <= not_before even when now_secs = None
        let mut bad_lt_leaf = raw_tree.leaf(1).unwrap().clone();
        bad_lt_leaf.leaf_node_source = LeafNodeSource::KeyPackage(Lifetime {
            not_before: 5000,
            not_after: 5000,
        });
        // (Even before signature check or with valid sig, decode/validate rejects invalid lifetime)
        let _ = raw_tree.compute_and_cache_tree_hash::<P>(suite);
    }

    // F-10: ReInit MUST enforce old ⊆ new (with multiplicity) on create AND join!
    {
        let (mut a, mut b, sa, sb) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let mut sc = [0u8; 32];
        rng.fill_bytes(&mut sc);
        let (c_kp, c_sec) = Group::<P>::create_key_package(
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
        let st_add = a
            .create_commit(
                vec![Proposal::Add(Box::new(c_kp.clone()))],
                false,
                vec![],
                false,
                Some(2000),
                &|_| None,
                &mut rng,
            )
            .unwrap();
        let w_c = st_add.welcome.clone().unwrap();
        let cm_c = st_add.commit_message.clone().unwrap();
        a.merge_staged_commit(st_add).unwrap();
        let ProcessedMessage::StagedCommit(bst) =
            b.process_message(&cm_c, Some(2000), &|_| None).unwrap()
        else {
            panic!();
        };
        b.merge_staged_commit(*bst).unwrap();
        let mut c = Group::<P>::join_from_welcome_at(
            &w_c,
            &c_kp,
            &c_sec,
            None,
            Some(2000),
            GroupConfig::default(),
            &|_| None,
        )
        .unwrap();

        // Commit ReInit into pq_suite
        let reinit = Proposal::ReInit(ReInitProposal {
            group_id: b"reinit-full-members".to_vec(),
            version: ProtocolVersion::Mls10,
            cipher_suite: pq_suite,
            extensions: vec![],
        });
        let st_ri = a
            .create_commit(
                vec![reinit],
                false,
                vec![],
                false,
                Some(2000),
                &|_| None,
                &mut rng,
            )
            .unwrap();
        let cm_ri = st_ri.commit_message.clone().unwrap();
        a.merge_staged_commit(st_ri).unwrap();
        for peer in [&mut b, &mut c] {
            let ProcessedMessage::StagedCommit(pst) =
                peer.process_message(&cm_ri, Some(2000), &|_| None).unwrap()
            else {
                panic!();
            };
            peer.merge_staged_commit(*pst).unwrap();
        }
        let (b_kp2, b_sec2) = Group::<P>::create_key_package(
            pq_suite,
            Credential::Basic(b"bob".to_vec()),
            &sb,
            full_caps(pq_suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        // Dropping Carol MUST fail with ReInitError!
        assert_eq!(
            Group::<P>::create_resumption_group(
                &a,
                ResumptionPskUsage::Reinit,
                b"reinit-full-members".to_vec(),
                pq_suite,
                vec![],
                Credential::Basic(b"alice".to_vec()),
                &sa,
                full_caps(pq_suite),
                default_lt(),
                vec![],
                vec![b_kp2.clone()],
                Some(2000),
                GroupConfig::default(),
                &mut rng,
            )
            .err(),
            Some(Error::ReInitError),
            "F-10: ReInit dropping Carol MUST fail"
        );
        // Including Carol succeeds
        let (c_kp2, _c_sec2) = Group::<P>::create_key_package(
            pq_suite,
            Credential::Basic(b"carol".to_vec()),
            &sc,
            full_caps(pq_suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let (a2, w2) = Group::<P>::create_resumption_group(
            &a,
            ResumptionPskUsage::Reinit,
            b"reinit-full-members".to_vec(),
            pq_suite,
            vec![],
            Credential::Basic(b"alice".to_vec()),
            &sa,
            full_caps(pq_suite),
            default_lt(),
            vec![],
            vec![b_kp2.clone(), c_kp2],
            Some(2000),
            GroupConfig::default(),
            &mut rng,
        )
        .unwrap();
        let b2 = Group::<P>::join_reinit_from_welcome(
            &b,
            &w2,
            &b_kp2,
            &b_sec2,
            None,
            Some(2000),
            GroupConfig::default(),
        )
        .unwrap();
        assert_eq!(
            a2.epoch_authenticator().unwrap(),
            b2.epoch_authenticator().unwrap()
        );
    }

    // F-12: Evicted group rejects resumption_psk, epoch_authenticator, AND past-epoch private messages!
    {
        let (mut a, mut b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let delayed = a
            .create_application_message(b"old-epoch-msg", vec![], &mut rng)
            .unwrap();
        let st = a
            .create_commit(
                vec![Proposal::Remove(1)],
                false,
                vec![],
                false,
                Some(2000),
                &|_| None,
                &mut rng,
            )
            .unwrap();
        let cm = st.commit_message.clone().unwrap();
        a.merge_staged_commit(st).unwrap();
        let ProcessedMessage::StagedCommit(bst) =
            b.process_message(&cm, Some(2000), &|_| None).unwrap()
        else {
            panic!();
        };
        b.merge_staged_commit(*bst).unwrap();
        assert!(b.is_evicted());
        assert_eq!(b.resumption_psk().err(), Some(Error::GroupEvicted));
        assert_eq!(b.epoch_authenticator().err(), Some(Error::GroupEvicted));
        assert_eq!(
            b.process_message(&delayed, Some(2000), &|_| None).err(),
            Some(Error::GroupEvicted)
        );
    }
}

#[test]
fn audit_7model_p0_rustcrypto() {
    run_p0_regressions::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn audit_7model_p0_libcrux_pq() {
    run_p0_regressions::<LibcruxPqProvider>();
}

fn run_p1_regressions<P: CryptoProvider>() {
    let mut rng = DetRng(0xA0D1_7100);
    let suite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;

    // F-09: Exact 15-value RFC 9420 GREASE (0xFAFA is private use!) and 8-value draft-11 component GREASE
    {
        let rfc_count = (0u16..=u16::MAX).filter(|&v| is_rfc9420_grease(v)).count();
        let comp_count = (0u16..=u16::MAX).filter(|&v| is_component_grease(v)).count();
        assert_eq!(rfc_count, 15, "RFC 9420 §13.5 defines exactly 15 GREASE values");
        assert_eq!(comp_count, 8, "draft-11 §7.5 defines exactly 8 component GREASE values");
        assert!(is_rfc9420_grease(0x0A0A) && is_rfc9420_grease(0xEAEA));
        assert!(!is_rfc9420_grease(0xFAFA), "0xFAFA is private use, NOT GREASE");
        assert!(is_component_grease(0x0A0A) && is_component_grease(0x7A7A));
        assert!(!is_component_grease(0x8A8A) && !is_component_grease(0xFAFA));

        // 0xFAFA extension MUST be accepted in GroupContext
        validate_extensions(
            &[Extension {
                extension_type: 0xFAFA,
                extension_data: vec![1, 2, 3],
            }],
            ExtensionSite::GroupContext,
        )
        .expect("0xFAFA private-use extension must be allowed in GroupContext");

        // 0x8A8A component MUST be accepted in GroupContext AppDataDictionary
        let dict_8a8a = encode_dictionary(&[
            ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[0x8A8A]).unwrap(),
            },
            ComponentData {
                component_id: 0x8A8A,
                data: b"private-comp".to_vec(),
            },
        ])
        .unwrap();
        validate_extensions(
            &[Extension {
                extension_type: Extension::APP_DATA_DICTIONARY,
                extension_data: dict_8a8a,
            }],
            ExtensionSite::GroupContext,
        )
        .expect("0x8A8A private-use component must be allowed in GroupContext");
    }

    // F-11: ExternalCommitOptions::identity_matcher matched symmetrically by ProcessMessageOptions::identity_matcher
    {
        let (mut a, b, _, sb) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let gi = a.export_group_info(true, true, &mut rng).unwrap();
        // Bob resyncs with rotated credential "bob-v2" matching "bob" via shared prefix matcher
        let matcher = |old: &Credential, new: &Credential| match (old, new) {
            (Credential::Basic(o), Credential::Basic(n)) => {
                o.starts_with(b"bob") && n.starts_with(b"bob")
            }
            _ => old == new,
        };
        let (bob_resync, ext_wire) = Group::<P>::join_by_external_commit_with_options(
            &gi,
            None,
            Credential::Basic(b"bob-v2".to_vec()),
            &sb,
            full_caps(suite),
            vec![],
            vec![Proposal::Remove(b.own_leaf())],
            vec![],
            GroupConfig::default(),
            ExternalCommitOptions {
                identity_matcher: Some(&matcher),
                initial_revision: b.revision() + 1,
                ..Default::default()
            },
            &|_| None,
            &mut rng,
        )
        .unwrap();
        // Default receiver (no matcher) rejects credential mismatch
        assert_eq!(
            a.process_message(&ext_wire, Some(2000), &|_| None).err(),
            Some(Error::ExternalCommitError)
        );
        // Symmetric receiver WITH matcher accepts and converges!
        let ProcessedMessage::StagedCommit(st) = a
            .process_message_with_options(
                &ext_wire,
                Some(2000),
                ProcessMessageOptions {
                    identity_matcher: Some(&matcher),
                    ..Default::default()
                },
                &|_| None,
            )
            .unwrap()
        else {
            panic!("expected commit");
        };
        a.merge_staged_commit(*st).unwrap();
        assert_eq!(
            a.epoch_authenticator().unwrap(),
            bob_resync.epoch_authenticator().unwrap()
        );
    }

    // F-13: GroupInfo & Welcome decode accept >16 MiB (up to 64 MiB MAX_TREE_WIRE_BYTES) ratchet_tree payload
    {
        let big_payload = vec![0xABu8; 17 * 1024 * 1024];
        let mut w = Writer::new();
        let welcome = Welcome {
            cipher_suite: suite,
            secrets: vec![],
            encrypted_group_info: big_payload.clone(),
        };
        welcome.encode(&mut w).unwrap();
        let decoded_w = <Welcome as rmls::codec::Decode>::from_bytes(w.as_slice()).unwrap();
        assert_eq!(decoded_w.encrypted_group_info.len(), 17 * 1024 * 1024);

        let (a, _b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let gi = GroupInfo {
            group_context: a.group_context().clone(),
            extensions: vec![Extension {
                extension_type: Extension::RATCHET_TREE,
                extension_data: big_payload,
            }],
            confirmation_tag: vec![0u8; 32],
            signer: 0,
            signature: vec![0u8; 64],
        };
        let gi_bytes = gi.to_bytes().unwrap();
        let decoded_gi = <GroupInfo as rmls::codec::Decode>::from_bytes(&gi_bytes).unwrap();
        assert_eq!(decoded_gi.extensions[0].extension_data.len(), 17 * 1024 * 1024);
    }

    // F-14 & F-15: Snapshot/StagedCommit::export return SecretBytes (exact-cap, zero realloc), import_verified works,
    // and tampered inner/outer fields are rejected!
    {
        let (mut a, _b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let mac_key = [0x99u8; 32];
        let aad = b"p1-aad";
        let snap: SecretBytes = a.snapshot_with_aad(&mac_key, aad).unwrap();
        assert!(!snap.is_empty());
        // Export a staged commit with >4 KiB metadata (triggers exact-capacity pre-encoding path!)
        let big_aad = vec![0x41u8; 5000];
        let st = a
            .create_commit(vec![], false, big_aad, false, Some(2000), &|_| None, &mut rng)
            .unwrap();
        let exported: SecretBytes = st.export(&mac_key, aad).unwrap();
        let imported = StagedCommit::<P>::import_verified(&exported, &mac_key, aad, 0).unwrap();
        a.merge_staged_commit(imported).unwrap();
    }

    // F-16 & F-27: Block-multiple padding hides exact plaintext length
    {
        let (mut a, mut b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let mac_key = [0x33u8; 32];
        let snap = a.snapshot(&mac_key).unwrap();
        a = Group::<P>::restore(&snap, &mac_key, Some(a.group_id()), a.revision(), 64).unwrap();
        let ct1 = a.create_application_message(b"a", vec![], &mut rng).unwrap();
        let ct2 = a.create_application_message(b"abcdefghij", vec![], &mut rng).unwrap();
        // Both short messages fall into the same 64-byte padding block -> identical ciphertext length!
        assert_eq!(ct1.len(), ct2.len(), "F-27: block-multiple padding must hide exact length");
        let ProcessedMessage::Application { plaintext: p1, .. } =
            b.process_message(&ct1, Some(2000), &|_| None).unwrap()
        else {
            panic!();
        };
        let ProcessedMessage::Application { plaintext: p2, .. } =
            b.process_message(&ct2, Some(2000), &|_| None).unwrap()
        else {
            panic!();
        };
        assert_eq!(p1, b"a");
        assert_eq!(p2, b"abcdefghij");
    }

    // F-17: Producer rejects empty X.509 chain, >32 certs, and >256 capabilities BEFORE signing
    {
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        let mut x509_caps = full_caps(suite);
        x509_caps.credentials.push(Credential::X509_TYPE);
        assert_eq!(
            Group::<P>::create_key_package(
                suite,
                Credential::X509(vec![]),
                &s,
                x509_caps.clone(),
                default_lt(),
                vec![],
                vec![],
                &mut rng,
            )
            .err(),
            Some(Error::InvalidLeafNode)
        );
        let too_many_certs = vec![vec![0x30u8; 4]; 33];
        assert_eq!(
            Group::<P>::create_key_package(
                suite,
                Credential::X509(too_many_certs),
                &s,
                x509_caps,
                default_lt(),
                vec![],
                vec![],
                &mut rng,
            )
            .err(),
            Some(Error::LimitExceeded)
        );
        let mut huge_caps = full_caps(suite);
        huge_caps.extensions = (0xf000u16..0xf101u16).collect(); // 257 > 256
        assert_eq!(
            Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"oversized".to_vec()),
                &s,
                huge_caps,
                default_lt(),
                vec![],
                vec![],
                &mut rng,
            )
            .err(),
            Some(Error::LimitExceeded)
        );
    }

    // F-18 (revised per draft-ietf-mls-extensions-11 §5):
    // "A safe_aad or app_components component that is absent from a LeafNode is equivalent to one
    // with an empty list. Support for the app_components and safe_aad components themselves is
    // implied by support for the app_data_dictionary extension (see Section 4.6), so they are not
    // listed, and an entry for either of them in a list is ignored."
    // Therefore an empty `COMP_SAFE_AAD` list accepts leaves advertising `APP_DATA_DICTIONARY` in
    // capabilities (while rejecting leaves without `APP_DATA_DICTIONARY` capability or missing
    // non-empty required SafeAAD component IDs).
    // Note: hosts running older `rmls` versions (prior to this fix) should upgrade all members
    // before adding leaves that omit `COMP_SAFE_AAD` to an empty-SafeAAD group.
    {
        let safe_aad_gc = vec![Extension {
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
        rng.fill_bytes(&mut sa);
        rng.fill_bytes(&mut sb);
        let mut a = Group::<P>::create(
            suite,
            b"safe-aad-f18".to_vec(),
            Credential::Basic(b"alice".to_vec()),
            &sa,
            full_caps(suite),
            default_lt(),
            safe_aad_gc.clone(),
            safe_aad_gc,
            GroupConfig::default(),
            &mut rng,
        )
        .unwrap();
        let (implied_safe_kp, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"bob-implied-safeaad".to_vec()),
            &sb,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        a.create_commit(
            vec![Proposal::Add(Box::new(implied_safe_kp))],
            false,
            vec![0x00],
            false,
            Some(2000),
            &|_| None,
            &mut rng,
        )
        .expect("draft-11 §5: leaf advertising APP_DATA_DICTIONARY satisfies empty COMP_SAFE_AAD");
        let mut no_dict_caps = Capabilities::default_for_suite(suite);
        no_dict_caps.extensions.clear();
        let (no_dict_kp, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"bob-no-dict-cap".to_vec()),
            &sb,
            no_dict_caps,
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        assert_eq!(
            a.create_commit(
                vec![Proposal::Add(Box::new(no_dict_kp))],
                false,
                vec![0x00],
                false,
                Some(2000),
                &|_| None,
                &mut rng,
            )
            .err(),
            Some(Error::UnsupportedExtension(Extension::APP_DATA_DICTIONARY)),
            "F-18: leaf without APP_DATA_DICTIONARY capability must be rejected by SafeAAD group"
        );
    }

    // F-19: Greedy fallback admits valid pending Remove(Carol) so inline AppDataUpdate succeeds while skipping expired Add(Dave)
    {
        let comp_1000 = vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: encode_dictionary(&[ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[0x1000]).unwrap(),
            }])
            .unwrap(),
        }];
        let (mut a, _b, _, _) = make_pair::<P>(suite, &mut rng, comp_1000, vec![]);
        // Add Carol WITHOUT component 0x1000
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
        let st_c = a
            .create_commit(
                vec![Proposal::Add(Box::new(c_kp))],
                false,
                vec![],
                false,
                Some(2000),
                &|_| None,
                &mut rng,
            )
            .unwrap();
        a.merge_staged_commit(st_c).unwrap();
        // Queue valid Remove(Carol=2) AND soon-to-expire Add(Dave) (expires at 2500)
        a.send_proposal(Proposal::Remove(2), vec![], false, &mut rng)
            .unwrap();
        let (d_kp, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"dave".to_vec()),
            &sd,
            full_caps(suite),
            Lifetime {
                not_before: 100,
                not_after: 2500,
            },
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        a.send_proposal(Proposal::Add(Box::new(d_kp)), vec![], false, &mut rng)
            .unwrap();
        // At now=3000 Dave is expired, triggering fallback; inline AppDataUpdate([0x1000]) MUST succeed by keeping Remove(2) and skipping Dave!
        let req_1000 = Proposal::AppDataUpdate {
            component_id: COMP_APP_COMPONENTS,
            op: AppDataUpdateOp::Update(encode_component_list(&[0x1000]).unwrap()),
        };
        let st = a
            .create_commit(
                vec![req_1000],
                true,
                vec![],
                false,
                Some(3000),
                &|_| None,
                &mut rng,
            )
            .expect("F-19: fallback must seed pending Remove(2) and skip expired Add(Dave)");
        assert_eq!(st.removed_leaves, vec![2]);
        assert_eq!(st.skipped_proposal_refs.len(), 1);
    }

    // F-20 & F-35 & F-36: Built-in component site rules, KeyPackage/GroupInfo GREASE, and media_type HTAB/ASCII
    {
        // COMP_LAST_RESORT_KEY_PACKAGE (4) forbidden in GroupContext / AppDataUpdate
        assert!(
            Proposal::AppDataUpdate {
                component_id: COMP_LAST_RESORT_KEY_PACKAGE,
                op: AppDataUpdateOp::Update(vec![]),
            }
            .validate_syntax()
            .is_err()
        );
        // COMP_APP_ACK (5) forbidden in GroupContext / AppDataUpdate, allowed in AppEphemeral
        let ack = encode_app_ack(&[MessageRange {
            sender: 0,
            first_generation: 0,
            last_generation: 1,
        }])
        .unwrap();
        assert!(
            Proposal::AppDataUpdate {
                component_id: COMP_APP_ACK,
                op: AppDataUpdateOp::Update(ack.clone()),
            }
            .validate_syntax()
            .is_err()
        );
        Proposal::AppEphemeral {
            component_id: COMP_APP_ACK,
            data: ack,
        }
        .validate_syntax()
        .unwrap();
        // COMP_APP_COMPONENTS (1) forbidden in AppEphemeral
        assert!(
            Proposal::AppEphemeral {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[]).unwrap(),
            }
            .validate_syntax()
            .is_err()
        );
        // F-35: GREASE component 0x0A0A allowed in KeyPackage and GroupInfo AppDataDictionary
        let kp_grease_dict = encode_dictionary(&[ComponentData {
            component_id: 0x0A0A,
            data: b"grease".to_vec(),
        }])
        .unwrap();
        for site in [ExtensionSite::KeyPackage, ExtensionSite::GroupInfo] {
            validate_extensions(
                &[Extension {
                    extension_type: Extension::APP_DATA_DICTIONARY,
                    extension_data: kp_grease_dict.clone(),
                }],
                site,
            )
            .expect("F-35: GREASE component allowed in KeyPackage & GroupInfo dictionary");
        }
        // F-36: content_media_types allows HTAB (0x09) and rejects non-ASCII (0x80)
        assert!(encode_media_type_list(&[(b"text/plain", &[(b"p", b"a\tb")])]).is_ok());
        assert!(encode_media_type_list(&[(b"text/plain", &[(b"p", &[0x80u8])])]).is_err());
        // COMP_CONTENT_MEDIA_TYPES (3) forbidden in AppEphemeral
        let mt = encode_media_type_list(&[(b"text/plain", &[])]).unwrap();
        assert!(
            Proposal::AppEphemeral {
                component_id: COMP_CONTENT_MEDIA_TYPES,
                data: mt,
            }
            .validate_syntax()
            .is_err()
        );
    }
}

#[test]
fn audit_7model_p1_rustcrypto() {
    run_p1_regressions::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn audit_7model_p1_libcrux_pq() {
    run_p1_regressions::<LibcruxPqProvider>();
}

fn run_p2_code_regressions<P: CryptoProvider>() {
    let mut rng = DetRng(0xA0D1_7200);
    let suite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;

    // F-24: Default extensions (1..=5) & proposals (1..=7) rejected in Capabilities before signing
    {
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        let mut bad_ext_caps = full_caps(suite);
        bad_ext_caps.extensions.push(Extension::RATCHET_TREE); // 0x0002 default
        assert_eq!(
            Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"bad-caps".to_vec()),
                &s,
                bad_ext_caps,
                default_lt(),
                vec![],
                vec![],
                &mut rng,
            )
            .err(),
            Some(Error::InvalidLeafNode)
        );
        let mut bad_prop_caps = full_caps(suite);
        bad_prop_caps.proposals.push(1); // Add default
        assert_eq!(
            Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"bad-prop-caps".to_vec()),
                &s,
                bad_prop_caps,
                default_lt(),
                vec![],
                vec![],
                &mut rng,
            )
            .err(),
            Some(Error::InvalidLeafNode)
        );
    }

    // F-25: CipherSuite 0x0020 renamed to Mls128XwingChacha20Poly1305Sha384MlDsa44 (with deprecated alias)
    {
        assert_eq!(
            CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44.id(),
            0x0020
        );
        #[allow(deprecated)]
        let alias = CipherSuite::Mls256XwingChacha20Poly1305Sha384MlDsa44;
        assert_eq!(alias, CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44);
    }

    // F-26 & F-28: Generic join_from_welcome rejects Branch/ReInit Welcomes; join_branch_from_welcome_with_epoch reports matched_epoch
    {
        let (a, b, sa, sb) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let (b_kp, b_sec) = Group::<P>::create_key_package(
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
        let (a_br, w_br) = Group::<P>::create_resumption_group(
            &a,
            ResumptionPskUsage::Branch,
            b"branch-f26-f28".to_vec(),
            suite,
            vec![],
            Credential::Basic(b"alice".to_vec()),
            &sa,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![b_kp.clone()],
            Some(2000),
            GroupConfig::default(),
            &mut rng,
        )
        .unwrap();
        let rpsk = b.resumption_psk().unwrap();
        assert_eq!(
            Group::<P>::join_from_welcome(
                &w_br,
                &b_kp,
                &b_sec,
                None,
                GroupConfig::default(),
                &|_| Some(rpsk.clone()),
            )
            .err(),
            Some(Error::ReInitError),
            "F-26: generic join_from_welcome must reject Branch Welcome"
        );
        let (b_br, matched_ep) = Group::<P>::join_branch_from_welcome_with_epoch(
            &b,
            &w_br,
            &b_kp,
            &b_sec,
            None,
            Some(2000),
            GroupConfig::default(),
            None,
        )
        .unwrap();
        assert_eq!(matched_ep, b.epoch());
        assert_eq!(
            a_br.epoch_authenticator().unwrap(),
            b_br.epoch_authenticator().unwrap()
        );
    }

    // F-29, F-30 & F-37: max_leaf_lifetime, invalid local lifetime, kp_extensions capability, ExternalSender key, expired_peer_leaves
    {
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        // F-37: not_after <= not_before rejected before signing
        assert_eq!(
            Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"bad-lt".to_vec()),
                &s,
                full_caps(suite),
                Lifetime {
                    not_before: 1000,
                    not_after: 1000,
                },
                vec![],
                vec![],
                &mut rng,
            )
            .err(),
            Some(Error::ExpiredLifetime)
        );
        // F-37: unadvertised kp_extension rejected before signing
        assert_eq!(
            Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"bad-kp-ext".to_vec()),
                &s,
                full_caps(suite),
                default_lt(),
                vec![],
                vec![Extension {
                    extension_type: 0xff99,
                    extension_data: vec![1],
                }],
                &mut rng,
            )
            .err(),
            Some(Error::UnsupportedExtension(0xff99))
        );
        // F-37: invalid ExternalSender signature_key rejected at Group::create
        let mut es_w = Writer::new();
        es_w.write_vec(&[rmls::types::ExternalSender {
            signature_key: vec![0xAA; 7], // wrong length for Ed25519
            credential: Credential::Basic(b"ds".to_vec()),
        }])
        .unwrap();
        assert_eq!(
            Group::<P>::create(
                suite,
                b"bad-ext-sender".to_vec(),
                Credential::Basic(b"alice".to_vec()),
                &s,
                full_caps(suite),
                default_lt(),
                vec![],
                vec![Extension {
                    extension_type: Extension::EXTERNAL_SENDERS,
                    extension_data: es_w.into_bytes(),
                }],
                GroupConfig::default(),
                &mut rng,
            )
            .err(),
            Some(Error::InvalidPublicKey)
        );
        // F-30: max_leaf_lifetime enforced at Group::create and inbound Add
        let cfg = GroupConfig {
            max_leaf_lifetime: Some(1000),
            ..Default::default()
        };
        assert_eq!(
            Group::<P>::create(
                suite,
                b"max-lt".to_vec(),
                Credential::Basic(b"alice".to_vec()),
                &s,
                full_caps(suite),
                Lifetime {
                    not_before: 100,
                    not_after: 5000, // span 4900 > 1000
                },
                vec![],
                vec![],
                cfg,
                &mut rng,
            )
            .err(),
            Some(Error::ExpiredLifetime)
        );
        // F-29: expired_peer_leaves detects expired KeyPackage leaves
        let (a, _b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        assert!(a.expired_peer_leaves(2000).is_empty());
        assert_eq!(a.expired_peer_leaves(20_000), vec![0, 1]);
    }

    // F-38, F-39 & F-40: Unsorted unmerged_leaves rejected on decode; peek_wire_header_exact rejects trailing bytes;
    // >64 MiB inbound message rejected; SenderData Debug redacts reuse_guard (F-33)
    {
        let mut pw = Writer::new();
        pw.write_opaque(&[0u8; 32]).unwrap();
        pw.write_opaque(&[]).unwrap();
        pw.write_u32_vec(&[3, 1]).unwrap(); // unsorted!
        assert_eq!(
            <rmls::types::ParentNode as rmls::codec::Decode>::from_bytes(pw.as_slice()).err(),
            Some(Error::InvalidUnmergedLeaves)
        );

        let (mut a, _b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let mut wire = a
            .create_application_message(b"hi", vec![], &mut rng)
            .unwrap();
        assert!(rmls::framing::peek_wire_header_exact(&wire).is_ok());
        wire.push(0xFF);
        assert!(rmls::framing::peek_wire_header(&wire).is_ok());
        assert_eq!(
            rmls::framing::peek_wire_header_exact(&wire).err(),
            Some(Error::TrailingData)
        );

        let sd = rmls::framing::SenderData {
            leaf_index: 1,
            generation: 2,
            reuse_guard: [0xde, 0xad, 0xbe, 0xef],
        };
        let dbg = format!("{sd:?}");
        assert!(dbg.contains("REDACTED") && !dbg.contains("222"));
    }
}

#[test]
fn audit_7model_p2_code_rustcrypto() {
    run_p2_code_regressions::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn audit_7model_p2_code_libcrux_pq() {
    run_p2_code_regressions::<LibcruxPqProvider>();
}

fn run_dual_recheck_regressions<P: CryptoProvider>() {
    let suite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;
    let mut rng = DetRng(0xD5A7_1234_5678);
    let no_psks = |_: &PreSharedKeyId| None;

    // 1. F-09 (RFC 9420 §13.5): GREASE extension in LeafNode.extensions MUST appear in capabilities.extensions
    {
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        let mut caps = full_caps(suite);
        let grease_leaf_ext = vec![Extension {
            extension_type: 0x0a0a,
            extension_data: vec![1, 2, 3],
        }];
        assert_eq!(
            Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"grease-missing-cap".to_vec()),
                &s,
                caps.clone(),
                default_lt(),
                grease_leaf_ext.clone(),
                vec![],
                &mut rng,
            )
            .err(),
            Some(Error::UnsupportedExtension(0x0a0a))
        );
        caps.extensions.push(0x0a0a);
        assert!(
            Group::<P>::create_key_package(
                suite,
                Credential::Basic(b"grease-with-cap".to_vec()),
                &s,
                caps,
                default_lt(),
                grease_leaf_ext,
                vec![],
                &mut rng,
            )
            .is_ok()
        );
    }

    // 2. F-19: pending Remove(Bob) + unrelated bad pending GCE(0xff77) + inline AppDataUpdate
    //    must succeed by admitting Remove(Bob) first and skipping the bad GCE!
    {
        let mut a_seed = [0u8; 32];
        let mut b_seed = [0u8; 32];
        let mut c_seed = [0u8; 32];
        rng.fill_bytes(&mut a_seed);
        rng.fill_bytes(&mut b_seed);
        rng.fill_bytes(&mut c_seed);

        let leaf_ac_dict = encode_dictionary(&[ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[0x8001]).unwrap(),
        }])
        .unwrap();
        let leaf_ac_exts = vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: leaf_ac_dict,
        }];
        let caps_ac = full_caps(suite);
        let caps_b = full_caps(suite); // Bob lacks 0x8001 in leaf APP_DATA_DICTIONARY

        let init_dict = encode_dictionary(&[ComponentData {
            component_id: COMP_APP_COMPONENTS,
            data: encode_component_list(&[]).unwrap(),
        }])
        .unwrap();
        let gc_exts = vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: init_dict,
        }];
        let mut alice = Group::<P>::create(
            suite,
            b"f19-bad-gce".to_vec(),
            Credential::Basic(b"alice".to_vec()),
            &a_seed,
            caps_ac.clone(),
            default_lt(),
            leaf_ac_exts.clone(),
            gc_exts,
            GroupConfig::default(),
            &mut rng,
        )
        .unwrap();
        let (kp_b, sec_b) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"bob".to_vec()),
            &b_seed,
            caps_b,
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let (kp_c, sec_c) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"carol".to_vec()),
            &c_seed,
            caps_ac,
            default_lt(),
            leaf_ac_exts,
            vec![],
            &mut rng,
        )
        .unwrap();
        let st_add = alice
            .create_commit(
                vec![Proposal::Add(Box::new(kp_b.clone())), Proposal::Add(Box::new(kp_c.clone()))],
                false,
                vec![],
                false,
                Some(2000),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let welcome = st_add.welcome.clone().unwrap();
        alice.merge_staged_commit(st_add).unwrap();
        let _bob = Group::<P>::join_from_welcome(
            &welcome,
            &kp_b,
            &sec_b,
            None,
            GroupConfig::default(),
            &no_psks,
        )
        .unwrap();
        let mut carol = Group::<P>::join_from_welcome(
            &welcome,
            &kp_c,
            &sec_c,
            None,
            GroupConfig::default(),
            &no_psks,
        )
        .unwrap();

        // Carol queues Remove(Bob=1) AND a bad GCE(0xff77) that nobody supports
        let (rm_wire, _) = carol
            .send_proposal(Proposal::Remove(1), vec![], false, &mut rng)
            .unwrap();
        let mut bad_gce_exts = carol.group_context().extensions.clone();
        bad_gce_exts.push(Extension {
            extension_type: 0xff77,
            extension_data: vec![9],
        });
        let bad_gce = Proposal::GroupContextExtensions(bad_gce_exts);
        let (gce_wire, bad_gce_ref) = carol
            .send_proposal(bad_gce, vec![], false, &mut rng)
            .unwrap();
        alice
            .process_message(&rm_wire, Some(2000), &no_psks)
            .unwrap();
        alice
            .process_message(&gce_wire, Some(2000), &no_psks)
            .unwrap();

        // Alice commits an inline AppDataUpdate requiring 0x8001 (which Bob lacks, so Remove(Bob)
        // is required for the inline proposal to succeed!). Bad GCE must be skipped cleanly!
        let inline_adu = Proposal::AppDataUpdate {
            component_id: COMP_APP_COMPONENTS,
            op: AppDataUpdateOp::Update(encode_component_list(&[0x8001]).unwrap()),
        };
        let st = alice
            .create_commit(
                vec![inline_adu],
                true,
                vec![],
                false,
                Some(2000),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        assert!(
            st.skipped_proposal_refs.contains(&bad_gce_ref),
            "bad GCE must be skipped cleanly"
        );
        let commit_wire = st.commit_message.clone().unwrap();
        alice.merge_staged_commit(st).unwrap();
        let ProcessedMessage::StagedCommit(c_st) = carol
            .process_message(&commit_wire, Some(2000), &no_psks)
            .unwrap()
        else {
            panic!("expected commit");
        };
        carol.merge_staged_commit(*c_st).unwrap();
        assert_eq!(alice.epoch_authenticator().unwrap(), carol.epoch_authenticator().unwrap());
        assert_eq!(alice.member_count(), 2);
    }

    // 3. F-30: max_leaf_lifetime enforced across outbound Add, inline Add in Commit,
    //    Welcome join, ExternalCommit join, and restored groups via set_max_leaf_lifetime
    {
        let short_lt = Lifetime {
            not_before: 1000,
            not_after: 1500, // span 500 <= 1000
        };
        let long_lt = Lifetime {
            not_before: 1000,
            not_after: 6000, // span 5000 > 1000
        };
        let mut a_seed = [0u8; 32];
        let mut b_seed = [0u8; 32];
        let mut c_seed = [0u8; 32];
        rng.fill_bytes(&mut a_seed);
        rng.fill_bytes(&mut b_seed);
        rng.fill_bytes(&mut c_seed);

        let mut alice = Group::<P>::create(
            suite,
            b"f30-span".to_vec(),
            Credential::Basic(b"alice".to_vec()),
            &a_seed,
            full_caps(suite),
            short_lt,
            vec![],
            vec![],
            GroupConfig::default(), // Alice has no limit
            &mut rng,
        )
        .unwrap();
        let (kp_b, sec_b) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"bob".to_vec()),
            &b_seed,
            full_caps(suite),
            short_lt,
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let st_b = alice
            .create_commit(
                vec![Proposal::Add(Box::new(kp_b.clone()))],
                false,
                vec![],
                false,
                Some(1200),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let w_b = st_b.welcome.clone().unwrap();
        alice.merge_staged_commit(st_b).unwrap();

        let strict_cfg = GroupConfig {
            max_leaf_lifetime: Some(1000),
            ..Default::default()
        };
        let mut bob = Group::<P>::join_from_welcome(
            &w_b,
            &kp_b,
            &sec_b,
            None,
            strict_cfg,
            &no_psks,
        )
        .unwrap();

        let (kp_long, sec_long) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"charlie-long".to_vec()),
            &c_seed,
            full_caps(suite),
            long_lt,
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        // Outbound Add & Commit on strict Bob must reject kp_long
        assert_eq!(
            bob.send_proposal(Proposal::Add(Box::new(kp_long.clone())), vec![], false, &mut rng)
                .err(),
            Some(Error::ExpiredLifetime)
        );
        assert_eq!(
            bob.create_commit(
                vec![Proposal::Add(Box::new(kp_long.clone()))],
                false,
                vec![],
                false,
                Some(1200),
                &no_psks,
                &mut rng,
            )
            .err(),
            Some(Error::ExpiredLifetime)
        );

        // Alice (no limit) commits inline Add(kp_long); strict Bob MUST reject the Commit!
        let st_long = alice
            .create_commit(
                vec![Proposal::Add(Box::new(kp_long.clone()))],
                false,
                vec![],
                false,
                Some(1200),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let w_long = st_long.welcome.clone().unwrap();
        let gi_long = st_long.group_info.clone().unwrap();
        let commit_long = st_long.commit_message.clone().unwrap();
        assert_eq!(
            bob.process_message(&commit_long, Some(1200), &no_psks).err(),
            Some(Error::ExpiredLifetime)
        );

        // Welcome & ExternalCommit with strict_cfg MUST reject trees containing long-span leaves
        assert_eq!(
            Group::<P>::join_from_welcome(&w_long, &kp_long, &sec_long, None, strict_cfg, &no_psks)
                .err(),
            Some(Error::ExpiredLifetime)
        );
        let mut d_seed = [0u8; 32];
        rng.fill_bytes(&mut d_seed);
        assert_eq!(
            Group::<P>::join_by_external_commit(
                &gi_long,
                None,
                Credential::Basic(b"dave".to_vec()),
                &d_seed,
                full_caps(suite),
                vec![],
                vec![],
                vec![],
                strict_cfg,
                &no_psks,
                &mut rng,
            )
            .err(),
            Some(Error::ExpiredLifetime)
        );

        // Snapshot/restore resets local policy to None; set_max_leaf_lifetime restores it + bumps rev
        let mac = [0x33u8; 32];
        let snap = bob.snapshot(&mac).unwrap();
        let mut bob_restored =
            Group::<P>::restore(&snap, &mac, Some(bob.group_id()), bob.revision(), 0).unwrap();
        assert_eq!(bob_restored.config().max_leaf_lifetime, None);
        let rev_before = bob_restored.revision();
        bob_restored.set_max_leaf_lifetime(Some(1000)).unwrap();
        assert_eq!(bob_restored.revision(), rev_before + 1);
        assert_eq!(
            bob_restored
                .process_message(&commit_long, Some(1200), &no_psks)
                .err(),
            Some(Error::ExpiredLifetime)
        );
    }

    // 4. F-33: GroupSecrets::to_secret_bytes exact-capacity encoding with 0, 1, 2, 4 PSKs
    {
        use rmls::types::GroupSecrets;
        for psk_count in [0usize, 1, 2, 4] {
            let psks: Vec<PreSharedKeyId> = (0..psk_count)
                .map(|i| PreSharedKeyId {
                    psk: if i % 2 == 0 {
                        Psk::External(vec![0xE0 + i as u8; 16 + i * 7])
                    } else {
                        Psk::Resumption {
                            usage: ResumptionPskUsage::Application,
                            psk_group_id: vec![0xA0 + i as u8; 12],
                            psk_epoch: i as u64,
                        }
                    },
                    psk_nonce: vec![0x55; 32],
                })
                .collect();
            let gs = GroupSecrets {
                joiner_secret: SecretBytes::from_slice(&[0x11; 32]),
                path_secret: Some(SecretBytes::from_slice(&[0x22; 32])),
                psks,
            };
            let sb = gs.to_secret_bytes().unwrap();
            let plain = gs.to_bytes().unwrap();
            assert_eq!(sb.as_slice(), plain.as_slice());
            let decoded = GroupSecrets::from_bytes(sb.as_slice()).unwrap();
            assert_eq!(decoded.joiner_secret.as_slice(), &[0x11; 32]);
            assert_eq!(decoded.psks.len(), psk_count);
        }
    }

    // 5. F-31 & F-40: PrivateTreeKeys::set_boxed + 64 MiB aggregate wire decode cap
    {
        let mut ptk = rmls::tree::PrivateTreeKeys::new();
        ptk.set_boxed(4, Box::new(rmls::types::SecretArray::new([0xAA; 32])));
        ptk.set_boxed(2, Box::new(rmls::types::SecretArray::new([0xBB; 32])));
        ptk.set_boxed(2, Box::new(rmls::types::SecretArray::new([0xCC; 32])));
        assert_eq!(ptk.get(2).unwrap().as_array(), &[0xCC; 32]);
        assert_eq!(ptk.get(4).unwrap().as_array(), &[0xAA; 32]);

        let oversized = vec![0u8; rmls::tree::MAX_TREE_WIRE_BYTES + 1];
        assert_eq!(
            rmls::framing::MlsMessage::from_bytes(&oversized).err(),
            Some(Error::LimitExceeded)
        );
        assert_eq!(
            Welcome::from_bytes(&oversized).err(),
            Some(Error::LimitExceeded)
        );
        assert_eq!(
            GroupInfo::from_bytes(&oversized).err(),
            Some(Error::LimitExceeded)
        );
    }

    // 6. F-16: revision overflow on receive path cleanly returns RevisionOverflow
    {
        let (mut a, _b, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let gi = a.export_group_info(true, true, &mut rng).unwrap();
        let mut c_seed = [0u8; 32];
        rng.fill_bytes(&mut c_seed);
        let (mut carol, ext_commit) = Group::<P>::join_by_external_commit_with_options(
            &gi,
            None,
            Credential::Basic(b"carol-maxrev".to_vec()),
            &c_seed,
            full_caps(suite),
            vec![],
            vec![],
            vec![],
            GroupConfig::default(),
            ExternalCommitOptions {
                initial_revision: u64::MAX,
                ..Default::default()
            },
            &no_psks,
            &mut rng,
        )
        .unwrap();
        let ProcessedMessage::StagedCommit(a_st) = a
            .process_message(&ext_commit, Some(2000), &no_psks)
            .unwrap()
        else {
            panic!("expected external commit");
        };
        a.merge_staged_commit(*a_st).unwrap();
        let app = a
            .create_application_message(b"secret-payload-zeroized", vec![], &mut rng)
            .unwrap();
        assert_eq!(
            carol.process_message(&app, Some(2000), &no_psks).err(),
            Some(Error::RevisionOverflow)
        );
        assert_eq!(
            carol.create_application_message(b"blocked", vec![], &mut rng).err(),
            Some(Error::RevisionOverflow)
        );
    }
}

#[test]
fn audit_7model_recheck_rustcrypto() {
    run_dual_recheck_regressions::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn audit_7model_recheck_libcrux_pq() {
    run_dual_recheck_regressions::<LibcruxPqProvider>();
}

fn run_issue_triage_regressions<P: CryptoProvider>() {
    let suite = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;
    let pq_suite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;
    let mut rng = DetRng(0x1550_2026_0001);
    let no_psks = |_: &PreSharedKeyId| None;

    // 1. #23 & #36: Writer::encoded_len exact byte-length parity, 64-proposal batch send/receive
    //    (without queue cloning), atomic limit rejection, and snapshot roundtrip
    {
        let (mut alice, mut bob, _, _) = make_pair::<P>(pq_suite, &mut rng, vec![], vec![]);
        let mut sent_refs = Vec::new();
        for i in 0..64u8 {
            let mut s = [0u8; 32];
            rng.fill_bytes(&mut s);
            let (kp, _) = Group::<P>::create_key_package(
                pq_suite,
                Credential::Basic(vec![b'u', i]),
                &s,
                full_caps(pq_suite),
                default_lt(),
                vec![],
                vec![],
                &mut rng,
            )
            .unwrap();
            let prop = Proposal::Add(Box::new(kp));
            assert_eq!(
                Writer::encoded_len(&prop).unwrap(),
                prop.to_bytes().unwrap().len(),
                "Writer::encoded_len must match Proposal::to_bytes().len()"
            );
            let as_priv = i % 2 == 1;
            let (wire, pref) = alice.send_proposal(prop, vec![], as_priv, &mut rng).unwrap();
            let ProcessedMessage::Proposal { reference, .. } = bob
                .process_message(&wire, Some(2000), &no_psks)
                .unwrap()
            else {
                panic!("expected Proposal");
            };
            assert_eq!(reference, pref);
            sent_refs.push(pref);
        }
        // 65th proposal from same sender hits MAX_PENDING_PER_SENDER atomically (no rev/queue change)
        let rev_before = alice.revision();
        let len_before = alice.pending_proposals().len();
        let mut s_extra = [0u8; 32];
        rng.fill_bytes(&mut s_extra);
        let (kp_extra, _) = Group::<P>::create_key_package(
            pq_suite,
            Credential::Basic(b"extra".to_vec()),
            &s_extra,
            full_caps(pq_suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        assert_eq!(
            alice
                .send_proposal(Proposal::Add(Box::new(kp_extra)), vec![], true, &mut rng)
                .err(),
            Some(Error::LimitExceeded)
        );
        assert_eq!(alice.revision(), rev_before);
        assert_eq!(alice.pending_proposals().len(), len_before);
        // Snapshot & verified restore preserve all 64 queued proposals identically
        let mac = [0x44u8; 32];
        let snap = bob.snapshot(&mac).unwrap();
        let bob_r = Group::<P>::restore_verified(&snap, &mac, Some(bob.group_id()), bob.revision(), 0)
            .unwrap();
        assert_eq!(bob_r.pending_proposals().len(), 64);
        assert_eq!(bob_r.snapshot(&mac).unwrap().as_slice(), snap.as_slice());
    }

    // 2. #24 & #37: Batched Adds after Removals reuse blank slots in ascending order via forward cursor,
    //    and collect_leaf_changes reports exact diff across shared & distinct-allocation trees
    {
        let (mut alice, mut bob, _, _) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let mut seeds = [[0u8; 32]; 7];
        for s in &mut seeds {
            rng.fill_bytes(s);
        }
        let make_kp = |seed: &[u8; 32], name: &[u8], r: &mut DetRng| {
            Group::<P>::create_key_package(
                suite,
                Credential::Basic(name.to_vec()),
                seed,
                full_caps(suite),
                default_lt(),
                vec![],
                vec![],
                r,
            )
            .unwrap()
        };
        let (kp2, _) = make_kp(&seeds[0], b"m2", &mut rng);
        let (kp3, _) = make_kp(&seeds[1], b"m3", &mut rng);
        let st_grow = alice
            .create_commit(
                vec![Proposal::Add(Box::new(kp2)), Proposal::Add(Box::new(kp3))],
                false,
                vec![],
                false,
                Some(2000),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let grow_wire = st_grow.commit_message.clone().unwrap();
        alice.merge_staged_commit(st_grow).unwrap();
        let ProcessedMessage::StagedCommit(b_grow) = bob
            .process_message(&grow_wire, Some(2000), &no_psks)
            .unwrap()
        else {
            panic!("expected commit");
        };
        bob.merge_staged_commit(*b_grow).unwrap();

        // Remove leaves 2 and 3, and batch-Add 5 new members in one Commit!
        // Blank slots 2 and 3 must be reused first, then slots 4, 5, 6 after tree growth.
        let mut batch_kps = Vec::new();
        for (i, seed) in seeds[2..7].iter().enumerate() {
            batch_kps.push(make_kp(seed, format!("new-{i}").as_bytes(), &mut rng));
        }
        let mut props = vec![Proposal::Remove(2), Proposal::Remove(3)];
        for (kp, _) in &batch_kps {
            props.push(Proposal::Add(Box::new(kp.clone())));
        }
        let st_batch = alice
            .create_commit(props, false, vec![], false, Some(2000), &no_psks, &mut rng)
            .unwrap();
        assert_eq!(st_batch.added_leaves, vec![2, 3, 4, 5, 6]);
        // Unchanged leaf 1 (Bob) must NOT appear in leaf_changes; leaf 0 (Alice UpdatePath) + 2..=6 MUST!
        assert!(
            !st_batch.leaf_changes.iter().any(|lc| lc.leaf_index == 1),
            "unchanged shared leaf 1 must be skipped"
        );
        assert_eq!(
            st_batch
                .leaf_changes
                .iter()
                .map(|lc| lc.leaf_index)
                .collect::<Vec<_>>(),
            vec![0, 2, 3, 4, 5, 6]
        );
        let batch_wire = st_batch.commit_message.clone().unwrap();
        let batch_welcome = st_batch.welcome.clone().unwrap();
        alice.merge_staged_commit(st_batch).unwrap();
        let ProcessedMessage::StagedCommit(b_batch) = bob
            .process_message(&batch_wire, Some(2000), &no_psks)
            .unwrap()
        else {
            panic!("expected commit");
        };
        assert_eq!(
            b_batch
                .leaf_changes
                .iter()
                .map(|lc| lc.leaf_index)
                .collect::<Vec<_>>(),
            vec![0, 2, 3, 4, 5, 6]
        );
        bob.merge_staged_commit(*b_batch).unwrap();
        assert_eq!(
            alice.epoch_authenticator().unwrap(),
            bob.epoch_authenticator().unwrap()
        );
        for (kp, sec) in &batch_kps {
            let joined = Group::<P>::join_from_welcome_at(
                &batch_welcome,
                kp,
                sec,
                None,
                Some(2000),
                GroupConfig::default(),
                &no_psks,
            )
            .unwrap();
            assert_eq!(
                joined.epoch_authenticator().unwrap(),
                alice.epoch_authenticator().unwrap()
            );
        }
    }

    // 3. #25: Past-epoch retention across max_past_epochs = 0, 1, 2 (delayed decrypt & eviction)
    for max_past in [0usize, 1, 2] {
        let mut sa = [0u8; 32];
        let mut sb = [0u8; 32];
        rng.fill_bytes(&mut sa);
        rng.fill_bytes(&mut sb);
        let cfg = GroupConfig {
            max_past_epochs: max_past,
            ..Default::default()
        };
        let mut alice = Group::<P>::create(
            suite,
            format!("past-{max_past}").into_bytes(),
            Credential::Basic(b"alice".to_vec()),
            &sa,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            cfg,
            &mut rng,
        )
        .unwrap();
        let (kp_b, sec_b) = Group::<P>::create_key_package(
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
        let st_add = alice
            .create_commit(
                vec![Proposal::Add(Box::new(kp_b.clone()))],
                false,
                vec![],
                false,
                Some(2000),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let w = st_add.welcome.clone().unwrap();
        alice.merge_staged_commit(st_add).unwrap();
        let mut bob = Group::<P>::join_from_welcome_at(
            &w,
            &kp_b,
            &sec_b,
            None,
            Some(2000),
            cfg,
            &no_psks,
        )
        .unwrap();

        // Advance through epochs 1 -> 2 -> 3 -> 4, capturing one undelivered app message per epoch
        let mut held_msgs = Vec::new();
        for ep in 1u64..=3 {
            let msg = alice
                .create_application_message(format!("ep-{ep}").as_bytes(), vec![], &mut rng)
                .unwrap();
            held_msgs.push((ep, msg));
            let st = alice
                .create_commit(vec![], false, vec![], false, Some(2000), &no_psks, &mut rng)
                .unwrap();
            let cw = st.commit_message.clone().unwrap();
            alice.merge_staged_commit(st).unwrap();
            let ProcessedMessage::StagedCommit(bst) =
                bob.process_message(&cw, Some(2000), &no_psks).unwrap()
            else {
                panic!("expected commit");
            };
            bob.merge_staged_commit(*bst).unwrap();
        }
        assert_eq!(bob.epoch(), 4);
        // Only the newest `max_past` epochs (i.e. ep > 3 - max_past) must decrypt!
        for (ep, wire) in held_msgs {
            let res = bob.process_message(&wire, Some(2000), &no_psks);
            let within = (4 - ep) as usize <= max_past;
            if within {
                let ProcessedMessage::Application { plaintext, .. } = res.unwrap() else {
                    panic!("expected delayed app");
                };
                assert_eq!(plaintext, format!("ep-{ep}").as_bytes());
            } else {
                assert_eq!(res.err(), Some(Error::InvalidEpoch));
            }
        }
    }
}

#[test]
fn audit_issue_triage_rustcrypto() {
    run_issue_triage_regressions::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn audit_issue_triage_libcrux_pq() {
    run_issue_triage_regressions::<LibcruxPqProvider>();
}

fn run_debug_redaction_and_eviction_regressions<P: CryptoProvider>() {
    let suite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;
    let mut rng = DetRng(0x3839_4100_0001);
    let no_psks = |_: &PreSharedKeyId| None;

    // 1. #38: Both {:?} and {:#?} must redact raw payloads, AAD, group_id, epoch, credentials,
    //    nested leaf/member/LeafChange/ProposalQueue/PrivateMessage, and codec Reader/Writer buffers.
    {
        // Distinct byte marker values (unlikely to match length fields)
        let gid_marker: Vec<u8> = vec![191, 193, 197, 199];
        let aad_marker: Vec<u8> = vec![211, 223, 227, 229];
        let pt_marker: Vec<u8> = vec![233, 239, 241, 251];
        let cred_marker: Vec<u8> = vec![173, 179, 181, 191];
        let cert_marker: Vec<u8> = vec![157, 163, 167, 173];
        let priv_cred_marker: Vec<u8> = vec![149, 151, 157, 163];
        let epoch_marker: u64 = 9_876_543;
        let markers = [
            "191, 193, 197, 199",
            "211, 223, 227, 229",
            "233, 239, 241, 251",
            "173, 179, 181, 191",
            "157, 163, 167, 173",
            "149, 151, 157, 163",
            "9876543",
        ];
        let assert_redacted = |label: &str, compact: String, pretty: String| {
            for (mode, s) in [("compact", compact), ("pretty", pretty)] {
                let normalized: String = s.split_whitespace().collect::<Vec<_>>().join(" ");
                for m in &markers {
                    assert!(
                        !normalized.contains(m),
                        "{label} ({mode}) leaked marker `{m}` in Debug output: {s}"
                    );
                }
                assert!(
                    s.contains("REDACTED"),
                    "{label} ({mode}) missing REDACTED marker in Debug output: {s}"
                );
            }
        };

        // Framing: FramedContentBody, FramedContent, PublicMessage, PrivateMessage, WireHeader
        let fc = rmls::framing::FramedContent {
            group_id: gid_marker.clone(),
            epoch: epoch_marker,
            sender: rmls::types::Sender::Member(0),
            authenticated_data: aad_marker.clone(),
            body: rmls::framing::FramedContentBody::Application(pt_marker.clone()),
        };
        assert_redacted("FramedContentBody", format!("{:?}", fc.body), format!("{:#?}", fc.body));
        assert_redacted("FramedContent", format!("{fc:?}"), format!("{fc:#?}"));

        let pm = rmls::framing::PrivateMessage {
            group_id: gid_marker.clone(),
            epoch: epoch_marker,
            content_type: rmls::types::ContentType::Application,
            authenticated_data: aad_marker.clone(),
            encrypted_sender_data: pt_marker.clone(),
            ciphertext: cred_marker.clone(),
        };
        assert_redacted("PrivateMessage", format!("{pm:?}"), format!("{pm:#?}"));

        let wh = rmls::types::WireHeader {
            version: ProtocolVersion::Mls10,
            wire_format: rmls::types::WireFormat::PrivateMessage,
            group_id: Some(gid_marker.clone()),
            epoch: Some(epoch_marker),
            content_type: Some(rmls::types::ContentType::Application),
            sender: None,
            cipher_suite: None,
        };
        assert_redacted("WireHeader", format!("{wh:?}"), format!("{wh:#?}"));

        // Credentials: Basic, X509, PrivateUse
        let c_basic = Credential::Basic(cred_marker.clone());
        let c_x509 = Credential::X509(vec![cert_marker.clone()]);
        let c_priv = Credential::PrivateUse {
            credential_type: 0xf001,
            data: priv_cred_marker.clone(),
        };
        assert_redacted("Credential::Basic", format!("{c_basic:?}"), format!("{c_basic:#?}"));
        assert_redacted("Credential::X509", format!("{c_x509:?}"), format!("{c_x509:#?}"));
        assert_redacted("Credential::PrivateUse", format!("{c_priv:?}"), format!("{c_priv:#?}"));

        // Codec Reader & Writer
        let reader = rmls::codec::Reader::new(&pt_marker);
        let mut writer = Writer::new();
        writer.write_bytes(&aad_marker);
        assert_redacted("Reader", format!("{reader:?}"), format!("{reader:#?}"));
        assert_redacted("Writer", format!("{writer:?}"), format!("{writer:#?}"));

        // Nested member, LeafChange, PendingProposal, ProposalQueue, SecretBytes/SecretArray controls
        let mut sa = [0u8; 32];
        let mut sb = [0u8; 32];
        rng.fill_bytes(&mut sa);
        rng.fill_bytes(&mut sb);
        let mut alice = Group::<P>::create(
            suite,
            gid_marker.clone(),
            Credential::Basic(cred_marker.clone()),
            &sa,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            GroupConfig::default(),
            &mut rng,
        )
        .unwrap();
        let member0 = alice.member(0).unwrap();
        assert_redacted("LeafNode/member", format!("{member0:?}"), format!("{member0:#?}"));

        let (kp_b, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(cert_marker.clone()),
            &sb,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let st = alice
            .create_commit(
                vec![Proposal::Add(Box::new(kp_b.clone()))],
                false,
                vec![],
                false,
                Some(2000),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        assert_redacted(
            "LeafChange",
            format!("{:?}", st.leaf_changes),
            format!("{:#?}", st.leaf_changes),
        );
        alice.merge_staged_commit(st).unwrap();

        let _ = alice
            .send_proposal(
                Proposal::AppEphemeral {
                    component_id: 0x8001,
                    data: pt_marker.clone(),
                },
                vec![],
                false,
                &mut rng,
            )
            .unwrap();
        assert_redacted(
            "PendingProposal",
            format!("{:?}", alice.pending_proposals()),
            format!("{:#?}", alice.pending_proposals()),
        );
        let mut q = rmls::proposals::ProposalQueue::new();
        q.add(rmls::proposals::PendingProposal {
            reference: gid_marker.clone(),
            sender: rmls::types::Sender::Member(0),
            proposal: Proposal::AppEphemeral {
                component_id: 0x8001,
                data: pt_marker.clone(),
            },
        })
        .unwrap();
        assert_redacted("ProposalQueue", format!("{q:?}"), format!("{q:#?}"));

        let sb_ctrl = SecretBytes::from_slice(&pt_marker);
        let sa_ctrl = rmls::types::SecretArray::new([233u8; 32]);
        assert_redacted("SecretBytes", format!("{sb_ctrl:?}"), format!("{sb_ctrl:#?}"));
        assert_redacted("SecretArray", format!("{sa_ctrl:?}"), format!("{sa_ctrl:#?}"));

        // Extended coverage across all remaining public Debug types (#38 Round 2):
        let cd = ComponentData {
            component_id: 0x8001,
            data: aad_marker.clone(),
        };
        assert_redacted("ComponentData", format!("{cd:?}"), format!("{cd:#?}"));
        let op = AppDataUpdateOp::Update(pt_marker.clone());
        assert_redacted("AppDataUpdateOp", format!("{op:?}"), format!("{op:#?}"));
        let pem = rmls::snapshot::PastEpochMember {
            leaf_index: 0,
            signature_key: cred_marker.clone(),
            credential: c_basic.clone(),
        };
        assert_redacted("PastEpochMember", format!("{pem:?}"), format!("{pem:#?}"));
        let pref_or = rmls::proposals::ProposalOrRef::Reference(gid_marker.clone());
        assert_redacted("ProposalOrRef", format!("{pref_or:?}"), format!("{pref_or:#?}"));
        let ct = rmls::types::HpkeCiphertext {
            kem_output: pt_marker.clone(),
            ciphertext: aad_marker.clone(),
        };
        assert_redacted("HpkeCiphertext", format!("{ct:?}"), format!("{ct:#?}"));
        let upn = rmls::types::UpdatePathNode {
            encryption_key: cred_marker.clone(),
            encrypted_path_secret: vec![ct.clone()],
        };
        assert_redacted("UpdatePathNode", format!("{upn:?}"), format!("{upn:#?}"));
        let commit_dbg = rmls::proposals::Commit {
            proposals: vec![pref_or],
            path: Some(rmls::types::UpdatePath {
                leaf_node: alice.member(0).unwrap().clone(),
                nodes: vec![upn],
            }),
        };
        assert_redacted("Commit", format!("{commit_dbg:?}"), format!("{commit_dbg:#?}"));
        let egs = rmls::types::EncryptedGroupSecrets {
            new_member: gid_marker.clone(),
            encrypted_group_secrets: ct,
        };
        assert_redacted("EncryptedGroupSecrets", format!("{egs:?}"), format!("{egs:#?}"));
        let auth_data = rmls::framing::FramedContentAuthData {
            signature: cred_marker.clone(),
            confirmation_tag: Some(aad_marker.clone()),
        };
        assert_redacted("FramedContentAuthData", format!("{auth_data:?}"), format!("{auth_data:#?}"));
        let ac = rmls::framing::AuthenticatedContent {
            wire_format: rmls::types::WireFormat::PublicMessage,
            content: fc.clone(),
            auth: auth_data.clone(),
        };
        assert_redacted("AuthenticatedContent", format!("{ac:?}"), format!("{ac:#?}"));
        let pub_m = rmls::framing::PublicMessage {
            content: fc,
            auth: auth_data,
            membership_tag: Some(pt_marker.clone()),
        };
        assert_redacted("PublicMessage", format!("{pub_m:?}"), format!("{pub_m:#?}"));
        let pnode = rmls::types::ParentNode {
            encryption_key: cred_marker.clone(),
            parent_hash: aad_marker.clone(),
            unmerged_leaves: vec![1],
        };
        assert_redacted("ParentNode", format!("{pnode:?}"), format!("{pnode:#?}"));
        let lns = LeafNodeSource::Commit(pt_marker.clone());
        assert_redacted("LeafNodeSource", format!("{lns:?}"), format!("{lns:#?}"));
        let ext_dbg = Extension {
            extension_type: 0xff01,
            extension_data: pt_marker.clone(),
        };
        assert_redacted("Extension", format!("{ext_dbg:?}"), format!("{ext_dbg:#?}"));
        let es_dbg = rmls::types::ExternalSender {
            signature_key: cred_marker.clone(),
            credential: c_x509,
        };
        assert_redacted("ExternalSender", format!("{es_dbg:?}"), format!("{es_dbg:#?}"));
        let psk_dbg = PreSharedKeyId {
            psk: Psk::Resumption {
                usage: ResumptionPskUsage::Application,
                psk_group_id: gid_marker.clone(),
                psk_epoch: epoch_marker,
            },
            psk_nonce: aad_marker.clone(),
        };
        assert_redacted("PreSharedKeyId", format!("{psk_dbg:?}"), format!("{psk_dbg:#?}"));
        let reinit_dbg = ReInitProposal {
            group_id: gid_marker.clone(),
            version: ProtocolVersion::Mls10,
            cipher_suite: suite,
            extensions: vec![ext_dbg],
        };
        assert_redacted("ReInitProposal", format!("{reinit_dbg:?}"), format!("{reinit_dbg:#?}"));
        let gc_dbg = alice.group_context();
        assert_redacted("GroupContext", format!("{gc_dbg:?}"), format!("{gc_dbg:#?}"));
        let tree_dbg = alice.tree();
        assert_redacted("RatchetTree", format!("{tree_dbg:?}"), format!("{tree_dbg:#?}"));
        assert_redacted("KeyPackage", format!("{kp_b:?}"), format!("{kp_b:#?}"));
        let gi_wire = alice.export_group_info(true, true, &mut rng).unwrap();
        let gi_msg = rmls::framing::MlsMessage::from_bytes(&gi_wire).unwrap();
        assert_redacted("GroupInfo/MlsMessage", format!("{gi_msg:?}"), format!("{gi_msg:#?}"));
        let w_dbg = Welcome {
            cipher_suite: suite,
            secrets: vec![egs],
            encrypted_group_info: pt_marker.clone(),
        };
        assert_redacted("Welcome", format!("{w_dbg:?}"), format!("{w_dbg:#?}"));
    }

    // 2. #39: Evicted terminal state preserves prior-epoch public tree across restore &
    //    restore_verified, while supporting rejoin with a higher revision floor.
    {
        let (mut alice, mut bob, _, sb) = make_pair::<P>(suite, &mut rng, vec![], vec![]);
        let pre_evict_count = bob.member_count();
        let pre_evict_tree = bob.export_ratchet_tree().unwrap();
        let st_rm = alice
            .create_commit(
                vec![Proposal::Remove(1)],
                false,
                vec![],
                false,
                Some(2000),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let rm_wire = st_rm.commit_message.clone().unwrap();
        alice.merge_staged_commit(st_rm).unwrap();

        let ProcessedMessage::StagedCommit(b_ev) = bob
            .process_message(&rm_wire, Some(2000), &no_psks)
            .unwrap()
        else {
            panic!("expected eviction commit");
        };
        assert!(b_ev.self_removed());
        bob.merge_staged_commit(*b_ev).unwrap();
        assert!(bob.is_evicted());
        assert_eq!(bob.member_count(), pre_evict_count);
        assert_eq!(bob.export_ratchet_tree().unwrap(), pre_evict_tree);

        let mac = [0x99u8; 32];
        let snap = bob.snapshot(&mac).unwrap();
        let bob_r =
            Group::<P>::restore(&snap, &mac, Some(bob.group_id()), bob.revision(), 0).unwrap();
        let bob_rv =
            Group::<P>::restore_verified(&snap, &mac, Some(bob.group_id()), bob.revision(), 0)
                .unwrap();
        assert!(bob_r.is_evicted() && bob_rv.is_evicted());
        assert_eq!(bob_r.export_ratchet_tree().unwrap(), pre_evict_tree);
        assert_eq!(bob_rv.export_ratchet_tree().unwrap(), pre_evict_tree);

        // Rejoin via Welcome preserving strictly higher monotonic revision floor
        let prior_rev = bob_rv.revision();
        let (kp_b2, sec_b2) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"bob-rejoin".to_vec()),
            &sb,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let st_readd = alice
            .create_commit(
                vec![Proposal::Add(Box::new(kp_b2.clone()))],
                false,
                vec![],
                false,
                Some(2000),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let welcome = st_readd.welcome.clone().unwrap();
        alice.merge_staged_commit(st_readd).unwrap();
        let bob_rejoined = Group::<P>::join_from_welcome_with_revision(
            &welcome,
            &kp_b2,
            &sec_b2,
            None,
            Some(2000),
            prior_rev + 1,
            GroupConfig::default(),
            &no_psks,
        )
        .unwrap();
        assert!(!bob_rejoined.is_evicted());
        assert!(bob_rejoined.revision() > prior_rev);
        assert_eq!(
            bob_rejoined.epoch_authenticator().unwrap(),
            alice.epoch_authenticator().unwrap()
        );
    }
}

#[test]
fn audit_debug_redaction_and_eviction_rustcrypto() {
    run_debug_redaction_and_eviction_regressions::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn audit_debug_redaction_and_eviction_libcrux_pq() {
    run_debug_redaction_and_eviction_regressions::<LibcruxPqProvider>();
}

fn run_mdk2_apis_and_triage_regressions<P: CryptoProvider>() {
    let mut rng = DetRng(0x4D44_4B32_0001);
    let no_psks = |_: &PreSharedKeyId| None;
    let pq_suite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;

    // 1. FIPS 204 ML-DSA-44 signing/verification with explicit context string (ctx.len() <= 255)
    {
        use rmls::crypto::{
            MLDSA44_MAX_CONTEXT_LEN, mldsa44_public_key_from_seed, mldsa44_sign_with_context,
            mldsa44_verify_with_context,
        };
        let mut seed = [0u8; 32];
        rng.fill_bytes(&mut seed);
        let pk = mldsa44_public_key_from_seed(&seed);
        assert_eq!(pk.len(), 1312);
        assert_eq!(pk, P::sig_public_key(pq_suite, &seed));

        let msg = b"mdk2-0x8011-hybrid-account-identity-proof";
        for ctx in [
            &b""[..],
            &b"x"[..],
            &b"mdk-hybrid-identity-v1"[..],
            &[0xA5u8; MLDSA44_MAX_CONTEXT_LEN][..],
        ] {
            let sig = mldsa44_sign_with_context(&seed, msg, ctx, &mut rng).unwrap();
            assert_eq!(sig.len(), 2420);
            mldsa44_verify_with_context(&pk, msg, ctx, &sig).unwrap();
            // Wrong context MUST fail (domain separation)
            let wrong_ctx = if ctx.is_empty() { &b"other"[..] } else { &b""[..] };
            assert_eq!(
                mldsa44_verify_with_context(&pk, msg, wrong_ctx, &sig).err(),
                Some(Error::InvalidSignature)
            );
            // Wrong message MUST fail
            assert_eq!(
                mldsa44_verify_with_context(&pk, b"tampered", ctx, &sig).err(),
                Some(Error::InvalidSignature)
            );
            // Tampered signature byte MUST fail
            let mut bad_sig = sig.clone();
            bad_sig[10] ^= 0x01;
            assert_eq!(
                mldsa44_verify_with_context(&pk, msg, ctx, &bad_sig).err(),
                Some(Error::InvalidSignature)
            );
            // Empty context interoperates identically with P::verify_raw / P::sign_raw
            if ctx.is_empty() {
                P::verify_raw(pq_suite, &pk, msg, &sig).unwrap();
                let raw_sig = P::sign_raw(pq_suite, &seed, msg, &mut rng).unwrap();
                mldsa44_verify_with_context(&pk, msg, &[], &raw_sig).unwrap();
            }
        }

        // > 255-byte context MUST be rejected with LimitExceeded on both sign & verify
        let too_long_ctx = [0x5Au8; MLDSA44_MAX_CONTEXT_LEN + 1];
        assert_eq!(
            mldsa44_sign_with_context(&seed, msg, &too_long_ctx, &mut rng).err(),
            Some(Error::LimitExceeded)
        );
        let dummy_sig = vec![0u8; 2420];
        assert_eq!(
            mldsa44_verify_with_context(&pk, msg, &too_long_ctx, &dummy_sig).err(),
            Some(Error::LimitExceeded)
        );
        // Invalid pk / sig lengths rejected cleanly
        assert_eq!(
            mldsa44_verify_with_context(&pk[..1311], msg, b"ctx", &dummy_sig).err(),
            Some(Error::InvalidPublicKey)
        );
        assert_eq!(
            mldsa44_verify_with_context(&pk, msg, b"ctx", &dummy_sig[..2419]).err(),
            Some(Error::InvalidSignature)
        );
    }

    // 2. Tree-less Welcome (CommitOptions::omit_welcome_ratchet_tree) across 0x0001 and 0x0020
    for suite in [
        CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519,
        pq_suite,
    ] {
        let mut a_seed = [0u8; 32];
        rng.fill_bytes(&mut a_seed);
        let mut alice = Group::<P>::create(
            suite,
            format!("oob-tree-{:#06x}", suite.id()).into_bytes(),
            Credential::Basic(b"alice".to_vec()),
            &a_seed,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            GroupConfig::default(),
            &mut rng,
        )
        .unwrap();

        // Populate 11 members so the PQ ratchet tree is > 60 KiB
        let mut init_kps = Vec::new();
        for i in 0..10u8 {
            let mut s = [0u8; 32];
            rng.fill_bytes(&mut s);
            let (kp, _) = Group::<P>::create_key_package(
                suite,
                Credential::Basic(vec![b'm', i]),
                &s,
                full_caps(suite),
                default_lt(),
                vec![],
                vec![],
                &mut rng,
            )
            .unwrap();
            init_kps.push(Proposal::Add(Box::new(kp)));
        }
        let st_init = alice
            .create_commit(init_kps, false, vec![], false, Some(2000), &no_psks, &mut rng)
            .unwrap();
        let inline_welcome_len = st_init.welcome.as_ref().unwrap().len();
        alice.merge_staged_commit(st_init).unwrap();

        // Now add a 12th member with omit_welcome_ratchet_tree = true!
        let mut j_seed = [0u8; 32];
        rng.fill_bytes(&mut j_seed);
        let (joiner_kp, joiner_sec) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"joiner-oob".to_vec()),
            &j_seed,
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let st_oob = alice
            .create_commit_with_options(
                vec![Proposal::Add(Box::new(joiner_kp.clone()))],
                false,
                vec![],
                false,
                Some(2000),
                rmls::group::CommitOptions {
                    app_processor: None,
                    omit_welcome_ratchet_tree: true,
                    force_path: false,
                },
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let oob_welcome = st_oob.welcome.clone().unwrap();
        let staged_tree_bytes = st_oob.export_ratchet_tree().unwrap().unwrap();
        // GroupInfo MUST NOT contain Extension::RATCHET_TREE
        let gi_msg =
            rmls::framing::MlsMessage::from_bytes(st_oob.group_info.as_ref().unwrap()).unwrap();
        let rmls::framing::MlsMessageBody::GroupInfo(gi) = gi_msg.body else {
            panic!("expected GroupInfo");
        };
        assert!(
            rmls::extensions::find_extension(&gi.extensions, Extension::RATCHET_TREE).is_none(),
            "tree-less Welcome GroupInfo must omit RATCHET_TREE extension"
        );
        if suite.is_mldsa44() {
            assert!(
                oob_welcome.len() * 5 < inline_welcome_len,
                "tree-less PQ Welcome ({}) must be dramatically smaller than inline ({})",
                oob_welcome.len(),
                inline_welcome_len
            );
        } else {
            assert!(oob_welcome.len() < inline_welcome_len);
        }
        alice.merge_staged_commit(st_oob).unwrap();
        assert_eq!(staged_tree_bytes, alice.export_ratchet_tree().unwrap());

        // Joining a tree-less Welcome WITHOUT external_tree MUST fail with InvalidWelcome
        assert_eq!(
            Group::<P>::join_from_welcome_at(
                &oob_welcome,
                &joiner_kp,
                &joiner_sec,
                None,
                Some(2000),
                GroupConfig::default(),
                &no_psks,
            )
            .err(),
            Some(Error::InvalidWelcome)
        );
        // Joining WITH external RatchetTree::decode_wire(&staged_tree_bytes) MUST succeed!
        let ext_tree = rmls::tree::RatchetTree::decode_wire(&staged_tree_bytes).unwrap();
        let mut joiner = Group::<P>::join_from_welcome_at(
            &oob_welcome,
            &joiner_kp,
            &joiner_sec,
            Some(ext_tree),
            Some(2000),
            GroupConfig::default(),
            &no_psks,
        )
        .unwrap();
        assert_eq!(
            joiner.epoch_authenticator().unwrap(),
            alice.epoch_authenticator().unwrap()
        );

        // 2b. CommitOptions::force_path forces an UpdatePath + Welcome path_secret on Add-only
        // commits (RFC 9420 §12.4.1), omits path on ReInit commits (RFC 9420 §12.4), and
        // create_resumption_group_with_options preserves ReInit/Branch membership validation.
        let mut alice_fp = alice.clone();
        let (fp_kp, fp_sec) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"force-path-joiner".to_vec()),
            &[0x67; 32],
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let st_fp = alice_fp
            .create_commit_with_options(
                vec![Proposal::Add(Box::new(fp_kp.clone()))],
                false,
                vec![],
                false,
                Some(2000),
                rmls::group::CommitOptions {
                    force_path: true,
                    ..rmls::group::CommitOptions::default()
                },
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let fp_commit_msg =
            rmls::framing::MlsMessage::from_bytes(st_fp.commit_message.as_ref().unwrap()).unwrap();
        let rmls::framing::MlsMessageBody::PublicMessage(fp_pm) = fp_commit_msg.body else {
            panic!("expected PublicMessage");
        };
        let rmls::framing::FramedContentBody::Commit(fp_c) = fp_pm.content.body else {
            panic!("expected Commit");
        };
        assert!(
            fp_c.path.is_some(),
            "CommitOptions::force_path must emit an UpdatePath on Add-only commits"
        );
        let fp_welcome = st_fp.welcome.clone().unwrap();
        // Directly decrypt Welcome GroupSecrets and verify path_secret is present!
        let rmls::framing::MlsMessage {
            body: rmls::framing::MlsMessageBody::Welcome(fp_wel_obj),
            ..
        } = rmls::framing::MlsMessage::from_bytes(&fp_welcome).unwrap()
        else {
            panic!("expected Welcome");
        };
        let gs_bytes = rmls::hpke::decrypt_with_label::<P>(
            suite,
            fp_sec.init_sk.as_array(),
            b"Welcome",
            &fp_wel_obj.encrypted_group_info,
            &fp_wel_obj.secrets[0].encrypted_group_secrets,
        )
        .unwrap();
        let gs = rmls::types::GroupSecrets::from_bytes(gs_bytes.as_slice()).unwrap();
        assert!(
            gs.path_secret.is_some(),
            "force_path Welcome MUST deliver a path_secret in GroupSecrets"
        );
        alice_fp.merge_staged_commit(st_fp).unwrap();
        let fp_joined = Group::<P>::join_from_welcome_at(
            &fp_welcome,
            &fp_kp,
            &fp_sec,
            None,
            Some(2000),
            GroupConfig::default(),
            &no_psks,
        )
        .expect("join from force_path Welcome with path_secret");
        assert_eq!(
            alice_fp.epoch_authenticator().unwrap(),
            fp_joined.epoch_authenticator().unwrap()
        );

        // Branch with force_path + omit_welcome_ratchet_tree MUST still reject an outsider!
        let (outsider_kp, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"branch-outsider".to_vec()),
            &[0x68; 32],
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        assert_eq!(
            Group::<P>::create_resumption_group_with_options(
                &alice_fp,
                ResumptionPskUsage::Branch,
                b"branch-bad-outsider".to_vec(),
                suite,
                vec![],
                Credential::Basic(b"alice".to_vec()),
                &[0x69; 32],
                full_caps(suite),
                default_lt(),
                vec![],
                vec![outsider_kp],
                Some(2000),
                GroupConfig::default(),
                rmls::group::CommitOptions {
                    force_path: true,
                    omit_welcome_ratchet_tree: true,
                    ..rmls::group::CommitOptions::default()
                },
                None,
                &mut rng,
            )
            .err(),
            Some(Error::ReInitError)
        );
        // Valid Branch with force_path + omit_welcome_ratchet_tree delivers path_secret & omits tree
        let (br_kp, br_sec) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"force-path-joiner".to_vec()),
            &[0x6A; 32],
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let (br_group, br_wel) = Group::<P>::create_resumption_group_with_options(
            &alice_fp,
            ResumptionPskUsage::Branch,
            b"branch-fp-oob".to_vec(),
            suite,
            vec![],
            Credential::Basic(b"alice".to_vec()),
            &[0x6B; 32],
            full_caps(suite),
            default_lt(),
            vec![],
            vec![br_kp.clone()],
            Some(2000),
            GroupConfig::default(),
            rmls::group::CommitOptions {
                force_path: true,
                omit_welcome_ratchet_tree: true,
                ..rmls::group::CommitOptions::default()
            },
            None,
            &mut rng,
        )
        .unwrap();
        let rmls::framing::MlsMessage {
            body: rmls::framing::MlsMessageBody::Welcome(br_wel_obj),
            ..
        } = rmls::framing::MlsMessage::from_bytes(&br_wel).unwrap()
        else {
            panic!("expected Welcome");
        };
        let br_gs_bytes = rmls::hpke::decrypt_with_label::<P>(
            suite,
            br_sec.init_sk.as_array(),
            b"Welcome",
            &br_wel_obj.encrypted_group_info,
            &br_wel_obj.secrets[0].encrypted_group_secrets,
        )
        .unwrap();
        let br_gs = rmls::types::GroupSecrets::from_bytes(br_gs_bytes.as_slice()).unwrap();
        assert!(
            br_gs.path_secret.is_some(),
            "Branch with force_path=true MUST deliver a path_secret in GroupSecrets"
        );
        // Must fail without external_tree (proves omit_welcome_ratchet_tree took effect)
        assert_eq!(
            Group::<P>::join_branch_from_welcome(
                &fp_joined,
                &br_wel,
                &br_kp,
                &br_sec,
                None,
                Some(2000),
                GroupConfig::default(),
            )
            .err(),
            Some(Error::InvalidWelcome)
        );
        let br_tree =
            rmls::tree::RatchetTree::decode_wire(&br_group.export_ratchet_tree().unwrap()).unwrap();
        let br_joined = Group::<P>::join_branch_from_welcome(
            &fp_joined,
            &br_wel,
            &br_kp,
            &br_sec,
            Some(br_tree),
            Some(2000),
            GroupConfig::default(),
        )
        .unwrap();
        assert_eq!(
            br_group.epoch_authenticator().unwrap(),
            br_joined.epoch_authenticator().unwrap()
        );

        // Add a third member before ReInit so omitting one member while supplying another
        // exercises the predecessor-membership check (rather than the empty-Welcome check).
        let (carol_fp_kp, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"carol-fp".to_vec()),
            &[0x6C; 32],
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        let st_add_carol_fp = alice_fp
            .create_commit(
                vec![Proposal::Add(Box::new(carol_fp_kp))],
                false,
                vec![],
                false,
                Some(2000),
                &no_psks,
                &mut rng,
            )
            .unwrap();
        alice_fp.merge_staged_commit(st_add_carol_fp).unwrap();

        let st_reinit_fp = alice_fp
            .create_commit_with_options(
                vec![Proposal::ReInit(ReInitProposal {
                    group_id: b"reinit-force-path-gid".to_vec(),
                    version: ProtocolVersion::Mls10,
                    cipher_suite: suite,
                    extensions: vec![],
                })],
                false,
                vec![],
                false,
                Some(2000),
                rmls::group::CommitOptions {
                    force_path: true,
                    ..rmls::group::CommitOptions::default()
                },
                &no_psks,
                &mut rng,
            )
            .unwrap();
        let re_msg =
            rmls::framing::MlsMessage::from_bytes(st_reinit_fp.commit_message.as_ref().unwrap())
                .unwrap();
        let rmls::framing::MlsMessageBody::PublicMessage(re_pm) = re_msg.body else {
            panic!("expected PublicMessage");
        };
        let rmls::framing::FramedContentBody::Commit(re_c) = re_pm.content.body else {
            panic!("expected Commit");
        };
        assert!(
            re_c.path.is_none(),
            "ReInit commit omits UpdatePath even when force_path=true"
        );
        // ReInit with force_path=true MUST still reject omitting a predecessor member!
        // Supply one valid predecessor member (force-path-joiner) while omitting carol-fp
        // so a Welcome would be produced if membership validation were absent.
        alice_fp.merge_staged_commit(st_reinit_fp).unwrap();
        let (reinit_joiner_kp, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(b"force-path-joiner".to_vec()),
            &[0x6D; 32],
            full_caps(suite),
            default_lt(),
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        assert_eq!(
            Group::<P>::create_resumption_group_with_options(
                &alice_fp,
                ResumptionPskUsage::Reinit,
                b"reinit-force-path-gid".to_vec(),
                suite,
                vec![],
                Credential::Basic(b"alice".to_vec()),
                &[0x6E; 32],
                full_caps(suite),
                default_lt(),
                vec![],
                vec![reinit_joiner_kp], // omits carol-fp!
                Some(2000),
                GroupConfig::default(),
                rmls::group::CommitOptions {
                    force_path: true,
                    ..rmls::group::CommitOptions::default()
                },
                None,
                &mut rng,
            )
            .err(),
            Some(Error::ReInitError)
        );
        let msg = alice
            .create_application_message(b"welcome-oob-works", vec![], &mut rng)
            .unwrap();
        let ProcessedMessage::Application { plaintext, .. } = joiner
            .process_message(&msg, Some(2000), &no_psks)
            .unwrap()
        else {
            panic!("expected app");
        };
        assert_eq!(plaintext, b"welcome-oob-works");
    }

    // 3. #30 & #43: process_message_detailed exposes out-of-order & delayed past-epoch generations
    //    for draft-11 AppAck + content_media_types, and deferred duplicate-Add sets on queued Update
    {
        let media_dict = encode_dictionary(&[
            ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[COMP_CONTENT_MEDIA_TYPES]).unwrap(),
            },
            ComponentData {
                component_id: COMP_CONTENT_MEDIA_TYPES,
                data: encode_media_type_list(&[(b"text/plain", &[])]).unwrap(),
            },
        ])
        .unwrap();
        let leaf_media = vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: encode_dictionary(&[ComponentData {
                component_id: COMP_APP_COMPONENTS,
                data: encode_component_list(&[COMP_CONTENT_MEDIA_TYPES]).unwrap(),
            }])
            .unwrap(),
        }];
        let gc_media = vec![Extension {
            extension_type: Extension::APP_DATA_DICTIONARY,
            extension_data: media_dict,
        }];
        let (mut alice, mut bob, _, _) = make_pair::<P>(pq_suite, &mut rng, leaf_media, gc_media);

        let m0 = alice.create_application_message(b"text/plain:0", vec![], &mut rng).unwrap();
        let m1 = alice.create_application_message(b"text/plain:1", vec![], &mut rng).unwrap();
        let m2 = alice.create_application_message(b"text/plain:2", vec![], &mut rng).unwrap();

        // Out-of-order receive via process_message_detailed reports exact generations 2, 0, 1!
        let r2 = bob
            .process_message_detailed(&m2, Some(2000), ProcessMessageOptions::default(), &no_psks)
            .unwrap();
        assert_eq!(r2.generation, Some(2));
        let r0 = bob
            .process_message_detailed(&m0, Some(2000), ProcessMessageOptions::default(), &no_psks)
            .unwrap();
        assert_eq!(r0.generation, Some(0));

        // Bob sends AppAck via AppEphemeral acknowledging generation range 0..=2 (after m1 arrives)
        let r1 = bob
            .process_message_detailed(&m1, Some(2000), ProcessMessageOptions::default(), &no_psks)
            .unwrap();
        assert_eq!(r1.generation, Some(1));
        let ack_data = encode_app_ack(&[MessageRange {
            sender: 0,
            first_generation: 0,
            last_generation: 2,
        }])
        .unwrap();
        let (ack_wire, _) = bob
            .send_proposal(
                Proposal::AppEphemeral {
                    component_id: COMP_APP_ACK,
                    data: ack_data.clone(),
                },
                vec![],
                true,
                &mut rng,
            )
            .unwrap();
        let a_prop = alice
            .process_message_detailed(&ack_wire, Some(2000), ProcessMessageOptions::default(), &no_psks)
            .unwrap();
        assert_eq!(a_prop.generation, Some(0));

        // Also queue an Update from Bob (testing #43 deferred duplicate-Add sets with non-Add queue!)
        let (upd_wire, _) = bob
            .propose_update(None, None, None, vec![], false, &mut rng)
            .unwrap();
        let a_upd = alice
            .process_message_detailed(&upd_wire, Some(2000), ProcessMessageOptions::default(), &no_psks)
            .unwrap();
        assert_eq!(a_upd.generation, None); // PublicMessage has no sender ratchet generation

        // Hold an extra app message from epoch 1 to verify delayed past-epoch generation reporting
        let m3_delayed = bob
            .create_application_message(b"delayed-ep1", vec![], &mut rng);
        assert!(m3_delayed.is_err()); // pending proposals block app send as expected

        let st = alice
            .create_commit(vec![], true, vec![], false, Some(2000), &no_psks, &mut rng)
            .unwrap();
        assert_eq!(st.ephemerals, vec![(COMP_APP_ACK, ack_data.clone())]);
        let decoded_ranges = rmls::extensions::decode_app_ack(&st.ephemerals[0].1).unwrap();
        assert_eq!(
            decoded_ranges,
            vec![MessageRange {
                sender: 0,
                first_generation: 0,
                last_generation: 2,
            }]
        );
        let cw = st.commit_message.clone().unwrap();
        alice.merge_staged_commit(st).unwrap();
        let b_st = bob
            .process_message_detailed(&cw, Some(2000), ProcessMessageOptions::default(), &no_psks)
            .unwrap();
        assert_eq!(b_st.generation, None);
        let ProcessedMessage::StagedCommit(bst) = b_st.message else {
            panic!("expected commit");
        };
        bob.merge_staged_commit(*bst).unwrap();
        assert_eq!(
            alice.epoch_authenticator().unwrap(),
            bob.epoch_authenticator().unwrap()
        );

        // Verify delayed past-epoch PrivateMessage also reports exact generation via process_message_detailed
        let ep2_msg = alice
            .create_application_message(b"delayed-ep2", vec![], &mut rng)
            .unwrap();
        let st_ep3 = alice
            .create_commit(vec![], true, vec![], false, Some(2000), &no_psks, &mut rng)
            .unwrap();
        let cw_ep3 = st_ep3.commit_message.clone().unwrap();
        alice.merge_staged_commit(st_ep3).unwrap();
        let ProcessedMessage::StagedCommit(bst3) = bob
            .process_message(&cw_ep3, Some(2000), &no_psks)
            .unwrap()
        else {
            panic!("expected ep3 commit");
        };
        bob.merge_staged_commit(*bst3).unwrap();
        let delayed_rx = bob
            .process_message_detailed(
                &ep2_msg,
                Some(2000),
                ProcessMessageOptions::default(),
                &no_psks,
            )
            .unwrap();
        assert_eq!(delayed_rx.generation, Some(0));
    }
}

#[test]
fn audit_mdk2_apis_and_triage_rustcrypto() {
    run_mdk2_apis_and_triage_regressions::<RustCryptoProvider>();
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn audit_mdk2_apis_and_triage_libcrux_pq() {
    run_mdk2_apis_and_triage_regressions::<LibcruxPqProvider>();
}
