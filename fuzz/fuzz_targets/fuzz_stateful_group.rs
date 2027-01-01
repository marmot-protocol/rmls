#![no_main]

use libfuzzer_sys::fuzz_target;
use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::extensions::{
    AppDataUpdateOp, COMP_APP_COMPONENTS, ComponentData, encode_component_list, encode_dictionary,
};
use rmls::group::{ExternalCommitOptions, Group, GroupConfig, ProcessedMessage};
use rmls::proposals::{Proposal, ReInitProposal};
use rmls::types::{
    Capabilities, CipherSuite, Credential, Error, Extension, Lifetime, PreSharedKeyId,
    ProtocolVersion, Psk, ResumptionPskUsage, SecretBytes,
};

#[cfg(feature = "libcrux-pq")]
type ActiveProvider = rmls::crypto::LibcruxPqProvider;
#[cfg(not(feature = "libcrux-pq"))]
type ActiveProvider = rmls::crypto::RustCryptoProvider;

struct FuzzRng(u64);
impl TryRng for FuzzRng {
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
impl TryCryptoRng for FuzzRng {}

const APP_COMP_CUSTOM: u16 = 0xFF20;
const EXT_CUSTOM: u16 = 0xFF01;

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

fuzz_target!(|data: &[u8]| {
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
    let mut members: Vec<([u8; 32], Vec<u8>, Group<ActiveProvider>)> = vec![(
        s0,
        b"m0".to_vec(),
        Group::<ActiveProvider>::create(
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

    for &op in data.iter().skip(4).take(24) {
        let choice = op % 13;
        match choice {
            0 if members.len() < 16 => {
                // Add member (up to 16 members!)
                let mut sk = [0u8; 32];
                rng.fill_bytes(&mut sk);
                let id = format!("m{next_id}").into_bytes();
                next_id += 1;
                let (kp, sec) = Group::<ActiveProvider>::create_key_package(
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
                let c = (op as usize) % members.len();
                let priv_c = (op & 0x80) != 0;
                let st = members[c]
                    .2
                    .create_commit(
                        vec![Proposal::Add(Box::new(kp.clone()))],
                        true,
                        vec![],
                        priv_c,
                        Some(100),
                        &psk_lookup,
                        &mut rng,
                    )
                    .expect("add commit must succeed");
                let wire = st.commit_message.clone().unwrap();
                let w = st.welcome.clone().unwrap();
                // Test StagedCommit::export/import crash-recovery roundtrip on update commits!
                let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                let st_imp = rmls::group::StagedCommit::<ActiveProvider>::import(
                    &st_blob,
                    &mac_key,
                    b"fuzz-stage",
                    0,
                )
                .expect("staged import");
                members[c].2.merge_staged_commit(st_imp).unwrap();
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
                let joined = Group::<ActiveProvider>::join_from_welcome(
                    &w,
                    &kp,
                    &sec,
                    None,
                    GroupConfig::default(),
                    &psk_lookup,
                )
                .expect("welcome join must succeed");
                members.push((sk, id, joined));
            }
            1 if members.len() > 1 => {
                // Remove member (exercises ghost-parent truncation)
                let c = (op as usize) % members.len();
                let v = (c + 1) % members.len();
                let v_leaf = members[v].2.own_leaf();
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
                // Test StagedCommit::export/import crash-recovery roundtrip on update commits!
                let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                let st_imp = rmls::group::StagedCommit::<ActiveProvider>::import(
                    &st_blob,
                    &mac_key,
                    b"fuzz-stage",
                    0,
                )
                .expect("staged import");
                members[c].2.merge_staged_commit(st_imp).unwrap();
                for (i, m) in members.iter_mut().enumerate() {
                    if i != c {
                        let ProcessedMessage::StagedCommit(bst) =
                            m.2.process_message(&wire, Some(100), &psk_lookup).unwrap()
                        else {
                            panic!("expected commit");
                        };
                        if i == v {
                            assert!(bst.self_removed());
                            m.2.merge_staged_commit(*bst).unwrap();
                            assert!(m.2.is_evicted());
                        } else {
                            m.2.merge_staged_commit(*bst).unwrap();
                        }
                    }
                }
                members.remove(v);
                delayed_msg = None;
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
                // Test StagedCommit::export/import crash-recovery roundtrip on update commits!
                let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                let st_imp = rmls::group::StagedCommit::<ActiveProvider>::import(
                    &st_blob,
                    &mac_key,
                    b"fuzz-stage",
                    0,
                )
                .expect("staged import");
                members[c].2.merge_staged_commit(st_imp).unwrap();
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
            4 if members.len() < 16 => {
                // ExternalCommit join OR ExternalCommit + inline Remove (self-resync!)
                let exp = (op as usize) % members.len();
                let gi = members[exp].2.export_group_info(true, true, &mut rng).unwrap();
                if members.len() > 1 && (op & 0x40) != 0 {
                    // Self-resync of member `target` with inline Remove!
                    let target = (exp + 1) % members.len();
                    let target_leaf = members[target].2.own_leaf();
                    let target_id = members[target].1.clone();
                    let mut new_sk = [0u8; 32];
                    rng.fill_bytes(&mut new_sk);
                    let opts = ExternalCommitOptions {
                        initial_revision: members[target].2.revision(),
                        ..ExternalCommitOptions::default()
                    };
                    let (resynced, wire) = Group::<ActiveProvider>::join_by_external_commit_with_options(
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
                        // A freshly externally-resynced member starts at the new epoch with no
                        // pre-resync epoch history (RFC 9420 forward secrecy), so any pre-resync
                        // delayed application message must be rejected with `Error::InvalidEpoch`.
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
                    let (joined, wire) = Group::<ActiveProvider>::join_by_external_commit(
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
                }
            }
            5 => {
                // Application message + retain one delayed message for past-epoch decrypt test!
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
                // External PSK commit
                let c = (op as usize) % members.len();
                let mut nonce = vec![0u8; suite.hash_len()];
                rng.fill_bytes(&mut nonce);
                let psk_prop = Proposal::PreSharedKey(PreSharedKeyId {
                    psk: Psk::External(b"fuzz-ext-psk".to_vec()),
                    psk_nonce: nonce,
                });
                // Also exercise invalid pending proposal filtering (unknown PSK must be cleanly skipped!)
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
                    .create_commit(vec![psk_prop], true, vec![], false, Some(100), &psk_lookup, &mut rng)
                    .expect("psk commit");
                let wire = st.commit_message.clone().unwrap();
                // Test StagedCommit::export/import crash-recovery roundtrip on update commits!
                let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                let st_imp = rmls::group::StagedCommit::<ActiveProvider>::import(
                    &st_blob,
                    &mac_key,
                    b"fuzz-stage",
                    0,
                )
                .expect("staged import");
                members[c].2.merge_staged_commit(st_imp).unwrap();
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
                // Test StagedCommit::export/import crash-recovery roundtrip on update commits!
                let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                let st_imp = rmls::group::StagedCommit::<ActiveProvider>::import(
                    &st_blob,
                    &mac_key,
                    b"fuzz-stage",
                    0,
                )
                .expect("staged import");
                members[c].2.merge_staged_commit(st_imp).unwrap();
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
                // Draft-11 AppDataUpdate + AppEphemeral commit
                let c = (op as usize) % members.len();
                let props = vec![
                    Proposal::AppDataUpdate {
                        component_id: APP_COMP_CUSTOM,
                        op: AppDataUpdateOp::Update(vec![op, 1, 2, 3]),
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
                let wire = st.commit_message.clone().unwrap();
                // Test StagedCommit::export/import crash-recovery roundtrip on update commits!
                let st_blob = st.export(&mac_key, b"fuzz-stage").expect("staged export");
                let st_imp = rmls::group::StagedCommit::<ActiveProvider>::import(
                    &st_blob,
                    &mac_key,
                    b"fuzz-stage",
                    0,
                )
                .expect("staged import");
                members[c].2.merge_staged_commit(st_imp).unwrap();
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
                // Competing-commit fork test: two members stage competing commits; winner merges,
                // loser's stale staged commit MUST return StaleStagedCommit!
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
            10 if members.len() >= 2 && members.len() <= 4 => {
                // Branch verification (non-destructive side branch check)
                let (sk0, ref id0, ref g0) = members[0];
                let (sk1, ref id1, ref g1) = members[1];
                let (kp1, sec1) = Group::<ActiveProvider>::create_key_package(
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
                let (b0, bw) = Group::<ActiveProvider>::create_resumption_group(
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
                let b1 = Group::<ActiveProvider>::join_branch_from_welcome(
                    g1,
                    &bw,
                    &kp1,
                    &sec1,
                    None,
                    Some(100),
                    GroupConfig::default(),
                )
                .expect("join branch");
                assert_eq!(b0.epoch_authenticator().unwrap(), b1.epoch_authenticator().unwrap());
            }
            11 if members.len() >= 2 && members.len() <= 3 => {
                // Full ReInit transition (potentially rotating cipher suite!)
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
                    .create_commit(vec![reinit], false, vec![], false, Some(100), &psk_lookup, &mut rng)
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
                    let (kp, sec) = Group::<ActiveProvider>::create_key_package(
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
                let (new_g0, w_reinit) = Group::<ActiveProvider>::create_resumption_group(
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
                    let new_g = Group::<ActiveProvider>::join_reinit_from_welcome(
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
            }
            _ => {
                // Delayed past-epoch decrypt (bounded by max_past_epochs!) + Snapshot v2 `restore_verified` roundtrip!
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
                let restored = Group::<ActiveProvider>::restore_verified(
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

        // Verify convergence across all live members after every step!
        let ref_ep = members[0].2.epoch();
        let ref_th = members[0].2.tree_hash().to_vec();
        let ref_ea = members[0].2.epoch_authenticator().unwrap().to_vec();
        for m in members.iter().skip(1) {
            assert_eq!(m.2.epoch(), ref_ep);
            assert_eq!(m.2.tree_hash(), ref_th.as_slice());
            assert_eq!(m.2.epoch_authenticator().unwrap(), ref_ea.as_slice());
        }
    }
});
