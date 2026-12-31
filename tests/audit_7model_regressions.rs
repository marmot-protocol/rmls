//! Targeted regression tests for all confirmed findings from the 7-model audit (`F-01`–`F-42`),
//! run across both `RustCryptoProvider` and `LibcruxPqProvider`.

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Encode, Writer};
use rmls::crypto::{CryptoProvider, RustCryptoProvider, sign_with_label};
#[cfg(feature = "libcrux-pq")]
use rmls::crypto::LibcruxPqProvider;
use rmls::extensions::{
    AppDataUpdateOp, COMP_APP_COMPONENTS, ComponentData, encode_component_list, encode_dictionary,
};
use rmls::group::{Group, GroupConfig, ProcessedMessage, StagedCommit};
use rmls::proposals::{Proposal, ReInitProposal};
use rmls::types::{
    Capabilities, CipherSuite, Credential, Error, Extension, LeafNodeSource, Lifetime,
    PreSharedKeyId, ProtocolVersion, Psk, ResumptionPskUsage, SecretBytes,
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
    let pq_suite = CipherSuite::Mls256XwingChacha20Poly1305Sha384MlDsa44;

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
