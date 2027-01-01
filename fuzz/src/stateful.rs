//! Generic stateful MLS protocol fuzz driver shared between:
//! - `fuzz_stateful_group` (real `RustCryptoProvider` / `LibcruxPqProvider`)
//! - `fuzz_stateful_protocol_fast` (`FastMockCryptoProvider`: ~10x faster per worker under ASan
//!   on PQ suite `0x0020`, ~109 exec/s per worker / 653 exec/s across 6 workers with `-s none -a`,
//!   and ~183 exec/s per worker / 1,099 exec/s across 6 workers with `-s none -O`)
//!
//! Both targets share the same byte-stream format (`data[0..4]` seed/suite header + `op % 13`
//! opcode stream) so seeds cross-replay cleanly. Note that `REAL_CRYPTO` keeps `max_ops = 24`
//! and `enable_extended_submodes = false` to preserve existing regression-seed schedules, while
//! `FAST_MOCK` enables up to 64 active leaves, 32 ops, and high-bit extended submodes.

use rand_core::Rng;
use rmls::crypto::CryptoProvider;
use rmls::extensions::{
    AppDataUpdateOp, COMP_APP_COMPONENTS, ComponentData, encode_component_list, encode_dictionary,
};
use rmls::group::{CommitOptions, ExternalCommitOptions, Group, GroupConfig, ProcessedMessage};
use rmls::proposals::{Proposal, ReInitProposal};
use rmls::types::{
    Capabilities, CipherSuite, Credential, Error, Extension, Lifetime, PreSharedKeyId,
    ProtocolVersion, Psk, ResumptionPskUsage, SecretBytes,
};

use crate::FuzzRng;

const APP_COMP_CUSTOM: u16 = 0xFF20;
const EXT_CUSTOM: u16 = 0xFF01;

/// Execution bounds differentiating real-crypto (`fuzz_stateful_group`) from
/// mock-crypto (`fuzz_stateful_protocol_fast`) while sharing the exact same seed format.
#[derive(Clone, Copy)]
pub struct StatefulLimits {
    /// Maximum total active leaves in the RatchetTree (up to 64 in fast mock mode).
    pub max_members: usize,
    /// Maximum live `Group` replicas kept synchronized in memory (avoids O(N^2) redundant
    /// `process_message` fanout on 32-64 leaf trees while still verifying every join/commit).
    pub max_live_replicas: usize,
    pub max_ops: usize,
    pub max_branch_members: usize,
    pub max_reinit_members: usize,
    /// Enable high-bit multi-Add / tree-less Welcome / AppDataUpdate::Remove extensions.
    pub enable_extended_submodes: bool,
}

impl StatefulLimits {
    /// Bounds used by real-crypto `fuzz_stateful_group` (keeps existing seed behavior exact).
    pub const REAL_CRYPTO: Self = Self {
        max_members: 16,
        max_live_replicas: 16,
        max_ops: 24,
        max_branch_members: 4,
        max_reinit_members: 3,
        enable_extended_submodes: false,
    };

    /// Deeper bounds used by `FastMockCryptoProvider` `fuzz_stateful_protocol_fast`.
    pub const FAST_MOCK: Self = Self {
        max_members: 64,
        max_live_replicas: 4,
        max_ops: 32,
        max_branch_members: 4,
        max_reinit_members: 4,
        enable_extended_submodes: true,
    };
}

fn caps(_suite: CipherSuite) -> Capabilities {
    Capabilities {
        versions: vec![ProtocolVersion::Mls10 as u16],
        cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
        extensions: vec![
            Extension::APP_DATA_DICTIONARY,
            Extension::LAST_RESORT_LEGACY,
            EXT_CUSTOM,
        ],
        proposals: vec![8, 9, 10],
        credentials: vec![Credential::BASIC_TYPE],
    }
}

fn leaf_app_dict() -> Vec<Extension> {
    let comp_list = encode_component_list(&[APP_COMP_CUSTOM]).unwrap();
    let dict = encode_dictionary(&[ComponentData {
        component_id: COMP_APP_COMPONENTS,
        data: comp_list,
    }])
    .unwrap();
    vec![Extension {
        extension_type: Extension::APP_DATA_DICTIONARY,
        extension_data: dict,
    }]
}

fn psk_lookup(id: &PreSharedKeyId) -> Option<SecretBytes> {
    match &id.psk {
        Psk::External(pid) if pid == b"fuzz-ext-psk" => Some(SecretBytes::from_slice(&[0x5Au8; 32])),
        _ => None,
    }
}

pub fn run_stateful_fuzz<P: CryptoProvider>(data: &[u8], limits: StatefulLimits) {
    if data.len() < 4 {
        return;
    }
    let mut suite = CipherSuite::ALL[(data[0] as usize) % 4];
    let mut rng = FuzzRng(u64::from_le_bytes([
        data[0], data[1], data[2], data[3], 0x11, 0x22, 0x33, 0x44,
    ]));
    let lt = Lifetime {
        not_before: 1,
        not_after: 10_000_000,
    };
    let mut s0 = [0u8; 32];
    rng.fill_bytes(&mut s0);
    let mut members: Vec<([u8; 32], Vec<u8>, Group<P>)> = vec![(
        s0,
        b"m0".to_vec(),
        Group::<P>::create(
            suite,
            b"fuzz-stateful".to_vec(),
            Credential::Basic(b"m0".to_vec()),
            &s0,
            caps(suite),
            lt,
            leaf_app_dict(),
            leaf_app_dict(),
            GroupConfig::default(),
            &mut rng,
        )
        .expect("create"),
    )];
    let mut next_id = 1u32;
    let mac_key = [0x77u8; 32];
    let mut delayed_msg: Option<(usize, u64, Vec<u8>, Vec<u8>)> = None;
    let mut app_comp_present = false;

    for &op in data.iter().skip(4).take(limits.max_ops) {
        let tree_member_count = members[0].2.member_count();
        let do_staged_roundtrip = !limits.enable_extended_submodes || (op & 0x10) != 0;
        let choice = op % 13;
        match choice {
            0 if tree_member_count < limits.max_members => {
                // Add 1 member (or batch-add up to 6 members in fast mode so 32-64 leaf trees form rapidly!)
                let room = limits.max_members.saturating_sub(tree_member_count);
                let batch_count = if limits.enable_extended_submodes && (op & 0x20) != 0 {
                    let want = if (op & 0x40) != 0 { 6 } else { 2 };
                    want.min(room)
                } else {
                    1
                };
                let omit_tree =
                    limits.enable_extended_submodes && (op & 0x40) != 0 && batch_count <= 2;
                let mut new_peers = Vec::with_capacity(batch_count);
                let mut props = Vec::with_capacity(batch_count);
                for _ in 0..batch_count {
                    let mut sk = [0u8; 32];
                    rng.fill_bytes(&mut sk);
                    let id = format!("m{next_id}").into_bytes();
                    next_id += 1;
                    let (kp, sec) = Group::<P>::create_key_package(
                        suite,
                        Credential::Basic(id.clone()),
                        &sk,
                        caps(suite),
                        lt,
                        leaf_app_dict(),
                        vec![],
                        &mut rng,
                    )
                    .expect("kp");
                    props.push(Proposal::Add(Box::new(kp.clone())));
                    new_peers.push((sk, id, kp, sec));
                }

                let c = (op as usize) % members.len();
                let priv_c = (op & 0x80) != 0;
                let st = members[c]
                    .2
                    .create_commit_with_options(
                        props,
                        true,
                        vec![],
                        priv_c,
                        Some(100),
                        CommitOptions {
                            app_processor: None,
                            omit_welcome_ratchet_tree: omit_tree,
                            ..CommitOptions::default()
                        },
                        &psk_lookup,
                        &mut rng,
                    )
                    .expect("add commit must succeed");
                let wire = st.commit_message.clone().unwrap();
                let w = st.welcome.clone().unwrap();
                let oob_tree = if omit_tree {
                    let wire_tree = st
                        .export_ratchet_tree()
                        .expect("export staged ratchet tree")
                        .expect("committer not removed");
                    Some(rmls::tree::RatchetTree::decode_wire(&wire_tree).expect("decode oob tree"))
                } else {
                    None
                };
                if do_staged_roundtrip {
                    let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                    let st_imp = if limits.enable_extended_submodes && (op & 0x08) != 0 {
                        rmls::group::StagedCommit::<P>::import_verified(
                            &st_blob,
                            &mac_key,
                            b"fuzz-stage",
                            0,
                        )
                        .expect("staged import_verified")
                    } else {
                        rmls::group::StagedCommit::<P>::import(&st_blob, &mac_key, b"fuzz-stage", 0)
                            .expect("staged import")
                    };
                    members[c].2.merge_staged_commit(st_imp).unwrap();
                } else {
                    members[c].2.merge_staged_commit(st).unwrap();
                }
                for (i, m) in members.iter_mut().enumerate() {
                    if i != c {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        m.2.merge_staged_commit(*bst).unwrap();
                    }
                }
                // Always verify Welcome join on the last added peer (plus all peers for small batches)
                let verify_from = if limits.enable_extended_submodes && new_peers.len() > 2 {
                    new_peers.len() - 1
                } else {
                    0
                };
                for (sk, id, kp, sec) in new_peers.into_iter().skip(verify_from) {
                    let joined = Group::<P>::join_from_welcome(
                        &w,
                        &kp,
                        &sec,
                        oob_tree.clone(),
                        GroupConfig::default(),
                        &psk_lookup,
                    )
                    .expect("welcome join must succeed");
                    members.push((sk, id, joined));
                }
                while members.len() > limits.max_live_replicas {
                    members.remove(1);
                    delayed_msg = None;
                }
            }
            1 if members.len() > 1 => {
                // Remove member (live replica OR passive leaf in a large 32-64 leaf tree!)
                let c = (op as usize) % members.len();
                let passive_target = if limits.enable_extended_submodes && (op & 0x20) != 0 {
                    let live_leaves: Vec<u32> = members.iter().map(|m| m.2.own_leaf()).collect();
                    members[c]
                        .2
                        .members()
                        .map(|(l, _)| l)
                        .find(|l| !live_leaves.contains(l))
                } else {
                    None
                };
                let (v_opt, v_leaf) = if let Some(pl) = passive_target {
                    (None, pl)
                } else {
                    let v = (c + 1) % members.len();
                    (Some(v), members[v].2.own_leaf())
                };
                let st = members[c]
                    .2
                    .create_commit(
                        vec![Proposal::Remove(v_leaf)],
                        true,
                        vec![],
                        (op & 0x80) != 0,
                        Some(100),
                        &psk_lookup,
                        &mut rng,
                    )
                    .expect("remove commit must succeed");
                let wire = st.commit_message.clone().unwrap();
                if do_staged_roundtrip {
                    let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                    let st_imp = rmls::group::StagedCommit::<P>::import(
                        &st_blob,
                        &mac_key,
                        b"fuzz-stage",
                        0,
                    )
                    .expect("staged import");
                    members[c].2.merge_staged_commit(st_imp).unwrap();
                } else {
                    members[c].2.merge_staged_commit(st).unwrap();
                }
                for (i, m) in members.iter_mut().enumerate() {
                    if i != c {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        if v_opt == Some(i) {
                            assert!(bst.self_removed());
                            m.2.merge_staged_commit(*bst).unwrap();
                            assert!(m.2.is_evicted());
                        } else {
                            m.2.merge_staged_commit(*bst).unwrap();
                        }
                    }
                }
                if let Some(v) = v_opt {
                    members.remove(v);
                    delayed_msg = None;
                }
            }
            2 => {
                // Propose Update + Commit pending (or empty update commit)
                let c = (op as usize) % members.len();
                if members.len() > 1 && (op & 0x40) != 0 {
                    let u = (c + 1) % members.len();
                    let (uw, _) = members[u]
                        .2
                        .propose_update(None, None, None, vec![], (op & 0x80) != 0, &mut rng)
                        .expect("propose_update");
                    for (i, m) in members.iter_mut().enumerate() {
                        if i != u {
                            assert!(matches!(
                                m.2.process_message(&uw, Some(100), &psk_lookup).unwrap(),
                                ProcessedMessage::Proposal { .. }
                            ));
                        }
                    }
                }
                let st = members[c]
                    .2
                    .create_commit(
                        vec![],
                        true,
                        vec![],
                        (op & 0x80) != 0,
                        Some(100),
                        &psk_lookup,
                        &mut rng,
                    )
                    .expect("update commit");
                let wire = st.commit_message.clone().unwrap();
                if do_staged_roundtrip {
                    let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                    let st_imp = rmls::group::StagedCommit::<P>::import(
                        &st_blob,
                        &mac_key,
                        b"fuzz-stage",
                        0,
                    )
                    .expect("staged import");
                    members[c].2.merge_staged_commit(st_imp).unwrap();
                } else {
                    members[c].2.merge_staged_commit(st).unwrap();
                }
                for (i, m) in members.iter_mut().enumerate() {
                    if i != c {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        m.2.merge_staged_commit(*bst).unwrap();
                    }
                }
            }
            3 if members.len() > 1 => {
                // SelfRemove + duplicate rejection + commit pending
                let leaver = (op as usize) % members.len();
                let committer = (leaver + 1) % members.len();
                let (sr, _) = members[leaver]
                    .2
                    .propose_self_remove(vec![], &mut rng)
                    .expect("self_remove");
                assert!(members[leaver].2.propose_self_remove(vec![], &mut rng).is_err());
                for (i, m) in members.iter_mut().enumerate() {
                    if i != leaver {
                        assert!(matches!(
                            m.2.process_message(&sr, Some(100), &psk_lookup).unwrap(),
                            ProcessedMessage::Proposal { .. }
                        ));
                    }
                }
                let st = members[committer]
                    .2
                    .create_commit(vec![], true, vec![], false, Some(100), &psk_lookup, &mut rng)
                    .expect("commit self_remove");
                let wire = st.commit_message.clone().unwrap();
                members[committer].2.merge_staged_commit(st).unwrap();
                for (i, m) in members.iter_mut().enumerate() {
                    if i != committer {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        if i == leaver {
                            assert!(bst.self_removed());
                        } else {
                            m.2.merge_staged_commit(*bst).unwrap();
                        }
                    }
                }
                members.remove(leaver);
                delayed_msg = None;
            }
            4 if tree_member_count < limits.max_members => {
                // ExternalCommit join OR ExternalCommit + inline Remove (self-resync)
                let exp = (op as usize) % members.len();
                let gi = members[exp]
                    .2
                    .export_group_info(true, true, &mut rng)
                    .unwrap();
                if members.len() > 1 && (op & 0x40) != 0 {
                    let target = (exp + 1) % members.len();
                    let target_leaf = members[target].2.own_leaf();
                    let target_id = members[target].1.clone();
                    let mut new_sk = [0u8; 32];
                    rng.fill_bytes(&mut new_sk);
                    let opts = ExternalCommitOptions {
                        initial_revision: members[target].2.revision(),
                        ..ExternalCommitOptions::default()
                    };
                    let (resynced, wire) = Group::<P>::join_by_external_commit_with_options(
                        &gi,
                        None,
                        Credential::Basic(target_id.clone()),
                        &new_sk,
                        caps(suite),
                        leaf_app_dict(),
                        vec![Proposal::Remove(target_leaf)],
                        vec![],
                        GroupConfig::default(),
                        opts,
                        &psk_lookup,
                        &mut rng,
                    )
                    .expect("external resync with Remove");
                    for (i, m) in members.iter_mut().enumerate() {
                        if i != target {
                            let ProcessedMessage::StagedCommit(bst) =
                                m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                            else {
                                panic!("expected commit");
                            };
                            m.2.merge_staged_commit(*bst).unwrap();
                        }
                    }
                    members[target] = (new_sk, target_id, resynced);
                    if let Some((idx, _, ref wire, _)) = delayed_msg
                        && idx == target
                    {
                        assert_eq!(
                            members[target]
                                .2
                                .process_message(wire, Some(100), &psk_lookup)
                                .err(),
                            Some(Error::InvalidEpoch)
                        );
                        delayed_msg = None;
                    }
                } else {
                    let mut sk = [0u8; 32];
                    rng.fill_bytes(&mut sk);
                    let id = format!("ext{next_id}").into_bytes();
                    next_id += 1;
                    let (joined, wire) = Group::<P>::join_by_external_commit(
                        &gi,
                        None,
                        Credential::Basic(id.clone()),
                        &sk,
                        caps(suite),
                        leaf_app_dict(),
                        vec![],
                        vec![],
                        GroupConfig::default(),
                        &psk_lookup,
                        &mut rng,
                    )
                    .expect("external join");
                    for m in members.iter_mut() {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        m.2.merge_staged_commit(*bst).unwrap();
                    }
                    members.push((sk, id, joined));
                    while members.len() > limits.max_live_replicas {
                        members.remove(1);
                        delayed_msg = None;
                    }
                }
            }
            5 => {
                // Application message + retain one delayed message for past-epoch decrypt test
                let s = (op as usize) % members.len();
                let payload = vec![op; 16];
                let wire = members[s]
                    .2
                    .create_application_message(&payload, vec![], &mut rng)
                    .expect("encrypt app");
                let n_members = members.len();
                for (i, m) in members.iter_mut().enumerate() {
                    if i == s {
                        continue;
                    }
                    if delayed_msg.is_none() && (op & 0x20) != 0 && i == (s + 1) % n_members {
                        delayed_msg = Some((i, m.2.epoch(), wire.clone(), payload.clone()));
                        continue;
                    }
                    let ProcessedMessage::Application { plaintext, .. } =
                        m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                    else {
                        panic!("expected app");
                    };
                    assert_eq!(plaintext, payload);
                }
            }
            6 => {
                // External PSK commit + invalid pending proposal filtering
                let c = (op as usize) % members.len();
                let mut nonce = vec![0u8; suite.hash_len()];
                rng.fill_bytes(&mut nonce);
                let psk_prop = Proposal::PreSharedKey(PreSharedKeyId {
                    psk: Psk::External(b"fuzz-ext-psk".to_vec()),
                    psk_nonce: nonce,
                });
                if members.len() > 1 && (op & 0x10) != 0 {
                    let s_bad = (c + 1) % members.len();
                    let bad_psk = Proposal::PreSharedKey(PreSharedKeyId {
                        psk: Psk::External(b"unknown-fuzz-psk".to_vec()),
                        psk_nonce: vec![0x99u8; suite.hash_len()],
                    });
                    let (bw, _) = members[s_bad]
                        .2
                        .send_proposal(bad_psk, vec![], false, &mut rng)
                        .expect("send unknown psk proposal");
                    for (i, m) in members.iter_mut().enumerate() {
                        if i != s_bad {
                            let _ = m.2.process_message(&bw, Some(100), &psk_lookup);
                        }
                    }
                }
                let st = members[c]
                    .2
                    .create_commit(
                        vec![psk_prop],
                        true,
                        vec![],
                        false,
                        Some(100),
                        &psk_lookup,
                        &mut rng,
                    )
                    .expect("psk commit");
                let wire = st.commit_message.clone().unwrap();
                if do_staged_roundtrip {
                    let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                    let st_imp = rmls::group::StagedCommit::<P>::import(
                        &st_blob,
                        &mac_key,
                        b"fuzz-stage",
                        0,
                    )
                    .expect("staged import");
                    members[c].2.merge_staged_commit(st_imp).unwrap();
                } else {
                    members[c].2.merge_staged_commit(st).unwrap();
                }
                for (i, m) in members.iter_mut().enumerate() {
                    if i != c {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        m.2.merge_staged_commit(*bst).unwrap();
                    }
                }
            }
            7 => {
                // GroupContextExtensions (preserve AppDataDictionary + update custom ext 0xFF01)
                let c = (op as usize) % members.len();
                let mut exts: Vec<Extension> = members[c]
                    .2
                    .group_context()
                    .extensions
                    .iter()
                    .filter(|e| e.extension_type != EXT_CUSTOM)
                    .cloned()
                    .collect();
                exts.push(Extension {
                    extension_type: EXT_CUSTOM,
                    extension_data: vec![op, 0xAB],
                });
                let st = members[c]
                    .2
                    .create_commit(
                        vec![Proposal::GroupContextExtensions(exts)],
                        true,
                        vec![],
                        false,
                        Some(100),
                        &psk_lookup,
                        &mut rng,
                    )
                    .expect("gce commit");
                let wire = st.commit_message.clone().unwrap();
                if do_staged_roundtrip {
                    let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                    let st_imp = rmls::group::StagedCommit::<P>::import(
                        &st_blob,
                        &mac_key,
                        b"fuzz-stage",
                        0,
                    )
                    .expect("staged import");
                    members[c].2.merge_staged_commit(st_imp).unwrap();
                } else {
                    members[c].2.merge_staged_commit(st).unwrap();
                }
                for (i, m) in members.iter_mut().enumerate() {
                    if i != c {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        m.2.merge_staged_commit(*bst).unwrap();
                    }
                }
            }
            8 => {
                // Draft-11 AppDataUpdate (Update or Remove) + AppEphemeral commit
                let c = (op as usize) % members.len();
                let (update_op, next_present) =
                    if limits.enable_extended_submodes && app_comp_present && (op & 0x40) != 0 {
                        (AppDataUpdateOp::Remove, false)
                    } else {
                        (AppDataUpdateOp::Update(vec![op, 1, 2, 3]), true)
                    };
                let props = vec![
                    Proposal::AppDataUpdate {
                        component_id: APP_COMP_CUSTOM,
                        op: update_op,
                    },
                    Proposal::AppEphemeral {
                        component_id: APP_COMP_CUSTOM,
                        data: vec![op, 9],
                    },
                ];
                let st = members[c]
                    .2
                    .create_commit(props, true, vec![], false, Some(100), &psk_lookup, &mut rng)
                    .expect("app_data_update + app_ephemeral commit");
                app_comp_present = next_present;
                let wire = st.commit_message.clone().unwrap();
                if do_staged_roundtrip {
                    let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                    let st_imp = rmls::group::StagedCommit::<P>::import(
                        &st_blob,
                        &mac_key,
                        b"fuzz-stage",
                        0,
                    )
                    .expect("staged import");
                    members[c].2.merge_staged_commit(st_imp).unwrap();
                } else {
                    members[c].2.merge_staged_commit(st).unwrap();
                }
                for (i, m) in members.iter_mut().enumerate() {
                    if i != c {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        m.2.merge_staged_commit(*bst).unwrap();
                    }
                }
            }
            9 if members.len() >= 2 => {
                // Competing-commit fork test
                let win_idx = (op as usize) % members.len();
                let lose_idx = (win_idx + 1) % members.len();
                let st_win = members[win_idx]
                    .2
                    .create_commit(vec![], true, vec![], false, Some(100), &psk_lookup, &mut rng)
                    .expect("win stage");
                let st_lose = members[lose_idx]
                    .2
                    .create_commit(vec![], true, vec![], false, Some(100), &psk_lookup, &mut rng)
                    .expect("lose stage");
                let win_wire = st_win.commit_message.clone().unwrap();
                members[win_idx].2.merge_staged_commit(st_win).unwrap();
                for (i, m) in members.iter_mut().enumerate() {
                    if i != win_idx {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&win_wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        m.2.merge_staged_commit(*bst).unwrap();
                    }
                }
                assert_eq!(
                    members[lose_idx].2.merge_staged_commit(st_lose),
                    Err(Error::StaleStagedCommit)
                );
            }
            10 if members.len() >= 2 && members.len() <= limits.max_branch_members => {
                // Branch verification (non-destructive side branch check)
                let (sk0, ref id0, ref g0) = members[0];
                let (sk1, ref id1, ref g1) = members[1];
                let (kp1, sec1) = Group::<P>::create_key_package(
                    suite,
                    Credential::Basic(id1.clone()),
                    &sk1,
                    caps(suite),
                    lt,
                    leaf_app_dict(),
                    vec![],
                    &mut rng,
                )
                .expect("branch kp");
                let (b0, bw) = Group::<P>::create_resumption_group(
                    g0,
                    ResumptionPskUsage::Branch,
                    format!("br-{next_id}").into_bytes(),
                    suite,
                    leaf_app_dict(),
                    Credential::Basic(id0.clone()),
                    &sk0,
                    caps(suite),
                    lt,
                    leaf_app_dict(),
                    vec![kp1.clone()],
                    Some(100),
                    GroupConfig::default(),
                    &mut rng,
                )
                .expect("create branch");
                next_id += 1;
                let b1 = Group::<P>::join_branch_from_welcome(
                    g1,
                    &bw,
                    &kp1,
                    &sec1,
                    None,
                    Some(100),
                    GroupConfig::default(),
                )
                .expect("join branch");
                assert_eq!(
                    b0.epoch_authenticator().unwrap(),
                    b1.epoch_authenticator().unwrap()
                );
            }
            11 if members.len() >= 2
                && members.len() <= limits.max_reinit_members
                && tree_member_count == members.len() =>
            {
                // Full ReInit transition (potentially rotating cipher suite)
                let next_suite = CipherSuite::ALL[((op >> 4) as usize) % 4];
                let new_gid = format!("reinit-{next_id}").into_bytes();
                next_id += 1;
                let reinit = Proposal::ReInit(ReInitProposal {
                    group_id: new_gid.clone(),
                    version: ProtocolVersion::Mls10,
                    cipher_suite: next_suite,
                    extensions: leaf_app_dict(),
                });
                let st = members[0]
                    .2
                    .create_commit(
                        vec![reinit],
                        false,
                        vec![],
                        false,
                        Some(100),
                        &psk_lookup,
                        &mut rng,
                    )
                    .expect("reinit commit");
                let wire = st.commit_message.clone().unwrap();
                members[0].2.merge_staged_commit(st).unwrap();
                for m in members.iter_mut().skip(1) {
                    let ProcessedMessage::StagedCommit(bst) =
                        m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                    else {
                        panic!("expected reinit commit");
                    };
                    m.2.merge_staged_commit(*bst).unwrap();
                }
                let mut peer_kps = Vec::new();
                let mut peer_secs = Vec::new();
                for (sk, id, _) in members.iter().skip(1) {
                    let (kp, sec) = Group::<P>::create_key_package(
                        next_suite,
                        Credential::Basic(id.clone()),
                        sk,
                        caps(next_suite),
                        lt,
                        leaf_app_dict(),
                        vec![],
                        &mut rng,
                    )
                    .expect("reinit kp");
                    peer_kps.push(kp);
                    peer_secs.push(sec);
                }
                let (sk0, ref id0, ref g0) = members[0];
                let (new_g0, w_reinit) = Group::<P>::create_resumption_group(
                    g0,
                    ResumptionPskUsage::Reinit,
                    new_gid,
                    next_suite,
                    leaf_app_dict(),
                    Credential::Basic(id0.clone()),
                    &sk0,
                    caps(next_suite),
                    lt,
                    leaf_app_dict(),
                    peer_kps.clone(),
                    Some(100),
                    GroupConfig::default(),
                    &mut rng,
                )
                .expect("create reinit successor");
                let mut new_members = vec![(sk0, id0.clone(), new_g0)];
                for (((sk, id, old_g), kp), sec) in members
                    .iter()
                    .skip(1)
                    .zip(peer_kps.iter())
                    .zip(peer_secs.iter())
                {
                    let new_g = Group::<P>::join_reinit_from_welcome(
                        old_g,
                        &w_reinit,
                        kp,
                        sec,
                        None,
                        Some(100),
                        GroupConfig::default(),
                    )
                    .expect("join reinit successor");
                    new_members.push((*sk, id.clone(), new_g));
                }
                members = new_members;
                suite = next_suite;
                delayed_msg = None;
                app_comp_present = false;
            }
            _ => {
                // Delayed past-epoch decrypt + Snapshot v2 `restore_verified` roundtrip
                if let Some((idx, sent_ep, wire, expected_pt)) = delayed_msg.take()
                    && idx < members.len()
                {
                    let cur_ep = members[idx].2.epoch();
                    let max_past = members[idx].2.config().max_past_epochs as u64;
                    let res = members[idx].2.process_message(&wire, Some(100), &psk_lookup);
                    if cur_ep.saturating_sub(sent_ep) <= max_past {
                        let ProcessedMessage::Application { plaintext, .. } =
                            res.expect("delayed past-epoch decrypt within window")
                        else {
                            panic!("expected app");
                        };
                        assert_eq!(plaintext, expected_pt);
                    } else {
                        assert_eq!(res.err(), Some(Error::InvalidEpoch));
                    }
                }
                let idx = (op as usize) % members.len();
                let rev = members[idx].2.revision();
                let snap = members[idx].2.snapshot(&mac_key).unwrap();
                let restored = Group::<P>::restore_verified(
                    &snap,
                    &mac_key,
                    Some(members[idx].2.group_id()),
                    rev,
                    0,
                )
                .expect("restore_verified must succeed");
                assert_eq!(
                    restored.epoch_authenticator().unwrap(),
                    members[idx].2.epoch_authenticator().unwrap()
                );
                members[idx].2 = restored;
            }
        }

        // Verify convergence across all live members after every step
        let ref_ep = members[0].2.epoch();
        let ref_th = members[0].2.tree_hash().to_vec();
        let ref_ea = members[0].2.epoch_authenticator().unwrap().to_vec();
        for m in members.iter().skip(1) {
            assert_eq!(m.2.epoch(), ref_ep);
            assert_eq!(m.2.tree_hash(), ref_th.as_slice());
            assert_eq!(m.2.epoch_authenticator().unwrap(), ref_ea.as_slice());
        }
    }
}
