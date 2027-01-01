//! Harvest valid MLS wire messages, Welcomes, GroupInfos, KeyPackages, RatchetTrees,
//! Snapshots, StagedCommits, IETF vector blobs (if fetched), and curated stateful/structured
//! seeds into a staging directory (default: `fuzz/live-corpus/harvest`) for `cargo fuzz cmin`.

use std::fs;
use std::path::{Path, PathBuf};

use rand_core::Rng;
use rmls::codec::Encode;
use rmls::crypto::RustCryptoProvider;
use rmls::extensions::{
    AppDataUpdateOp, COMP_APP_COMPONENTS, ComponentData, encode_component_list, encode_dictionary,
};
use rmls::framing::{MlsMessage, MlsMessageBody};
use rmls::group::{CommitOptions, Group, GroupConfig, ProcessedMessage};
use rmls::proposals::{Proposal, ReInitProposal};
use rmls::types::{
    Capabilities, CipherSuite, Credential, Extension, Lifetime, PreSharedKeyId, ProtocolVersion,
    Psk, SecretBytes,
};
use rmls_fuzz::FuzzRng;

const APP_COMP_CUSTOM: u16 = 0xFF20;
const EXT_CUSTOM: u16 = 0xFF01;
const SNAP_MAC_KEY: [u8; 32] = [0x42u8; 32];

fn caps() -> Capabilities {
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
        Psk::External(pid) if pid == b"harvest-psk" => Some(SecretBytes::from_slice(&[0x5Au8; 32])),
        _ => None,
    }
}

fn write_seed(dir: &Path, name: &str, bytes: &[u8]) {
    fs::create_dir_all(dir).expect("mkdir seed dir");
    fs::write(dir.join(name), bytes).expect("write seed");
}

fn decode_hex(s: &str) -> Option<Vec<u8>> {
    if s.len() < 8 || !s.len().is_multiple_of(2) || s.len() > 131_072 {
        return None;
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.as_chunks::<2>().0 {
        let hi = hex_val(pair[0])?;
        let lo = hex_val(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Zero-dependency scanner extracting hex-encoded MLS wire blobs from `fixtures/ietf/*.json`.
fn harvest_ietf_vectors(ietf_dir: &Path, wire_out: &Path, structured_out: &Path) -> usize {
    let Ok(entries) = fs::read_dir(ietf_dir) else {
        return 0;
    };
    let interesting_keys = [
        "\"ratchet_tree\"",
        "\"welcome\"",
        "\"mls_welcome\"",
        "\"group_info\"",
        "\"mls_group_info\"",
        "\"key_package\"",
        "\"mls_key_package\"",
        "\"public_message\"",
        "\"public_message_application\"",
        "\"public_message_proposal\"",
        "\"public_message_commit\"",
        "\"private_message\"",
        "\"proposal_pub\"",
        "\"proposal_priv\"",
        "\"commit_pub\"",
        "\"commit_priv\"",
        "\"application_priv\"",
        "\"proposal\"",
        "\"commit\"",
        "\"mls_message\"",
        "\"message\"",
        "\"tree\"",
    ];
    let mut count = 0usize;
    let mut per_key: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
    let mut paths: Vec<PathBuf> = entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("json"))
        .collect();
    paths.sort();

    for path in paths {
        let Ok(text) = fs::read_to_string(&path) else {
            continue;
        };
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("vec");
        let mut local_idx = 0usize;
        for line in text.lines() {
            let trimmed = line.trim();
            let Some(&matched_key) = interesting_keys.iter().find(|k| trimmed.starts_with(*k))
            else {
                continue;
            };
            let Some((_, rhs)) = trimmed.split_once(':') else {
                continue;
            };
            let val = rhs.trim().trim_end_matches(',').trim();
            let Some(hex_str) = val.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
                continue;
            };
            if let Some(blob) = decode_hex(hex_str) {
                let name = format!("ietf_{stem}_{local_idx:04}");
                write_seed(wire_out, &name, &blob);
                write_seed(structured_out, &name, &blob);
                *per_key.entry(matched_key).or_insert(0) += 1;
                local_idx += 1;
                count += 1;
                if local_idx >= 64 {
                    break;
                }
            }
        }
    }
    if !per_key.is_empty() {
        let summary: Vec<String> = per_key
            .iter()
            .map(|(k, v)| format!("{}={v}", k.trim_matches('"')))
            .collect();
        println!("IETF vector counts by key: {}", summary.join(", "));
    }
    count
}

fn harvest_live_protocol_artifacts(out_root: &Path) -> usize {
    let wire_dir = out_root.join("fuzz_wire_roundtrip");
    let struct_dir = out_root.join("fuzz_structured_wire");
    let snap_dir = out_root.join("fuzz_snapshot_roundtrip");
    let mut count = 0usize;

    let lt = Lifetime {
        not_before: 1,
        not_after: 10_000_000,
    };

    for (s_idx, suite) in CipherSuite::ALL.iter().copied().enumerate() {
        let tag = format!("s{s_idx}_{:04x}", suite.id());
        let mut rng = FuzzRng(0x4A57_0000 ^ u64::from(suite.id()));
        let mut sa = [0u8; 32];
        let mut sb = [0u8; 32];
        let mut sc = [0u8; 32];
        rng.fill_bytes(&mut sa);
        rng.fill_bytes(&mut sb);
        rng.fill_bytes(&mut sc);

        let mut alice = Group::<RustCryptoProvider>::create(
            suite,
            b"struct-wire-gid".to_vec(),
            Credential::Basic(b"alice".to_vec()),
            &sa,
            caps(),
            lt,
            leaf_app_dict(),
            leaf_app_dict(),
            GroupConfig::default(),
            &mut rng,
        )
        .expect("create alice");

        let (b_kp, b_sec) = Group::<RustCryptoProvider>::create_key_package(
            suite,
            Credential::Basic(b"bob".to_vec()),
            &sb,
            caps(),
            lt,
            leaf_app_dict(),
            vec![],
            &mut rng,
        )
        .expect("bob kp");

        // KeyPackage (wrapped MlsMessage + standalone)
        let kp_msg = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::KeyPackage(Box::new(b_kp.clone())),
        }
        .to_bytes()
        .unwrap();
        for dir in [&wire_dir, &struct_dir] {
            write_seed(dir, &format!("{tag}_kp_msg"), &kp_msg);
            write_seed(dir, &format!("{tag}_kp_raw"), &b_kp.to_bytes().unwrap());
        }
        count += 2;

        // Public Add Commit + Welcome (inline tree) + StagedCommit export
        let st_add = alice
            .create_commit(
                vec![Proposal::Add(Box::new(b_kp.clone()))],
                false,
                vec![],
                false,
                Some(100),
                &psk_lookup,
                &mut rng,
            )
            .expect("add bob");
        let add_commit = st_add.commit_message.clone().unwrap();
        let welcome = st_add.welcome.clone().unwrap();
        let staged_blob = st_add.export(&SNAP_MAC_KEY, &[]).unwrap();
        write_seed(&snap_dir, &format!("{tag}_staged_add"), &staged_blob);
        for dir in [&wire_dir, &struct_dir] {
            write_seed(dir, &format!("{tag}_pub_commit_add"), &add_commit);
            write_seed(dir, &format!("{tag}_welcome"), &welcome);
        }
        count += 3;

        alice.merge_staged_commit(st_add).unwrap();
        let mut bob = Group::<RustCryptoProvider>::join_from_welcome(
            &welcome,
            &b_kp,
            &b_sec,
            None,
            GroupConfig::default(),
            &psk_lookup,
        )
        .expect("bob join");

        // RatchetTree + GroupInfo
        let tree_bytes = alice.export_ratchet_tree().unwrap();
        let gi_bytes = alice.export_group_info(true, true, &mut rng).unwrap();
        for dir in [&wire_dir, &struct_dir] {
            write_seed(dir, &format!("{tag}_tree"), &tree_bytes);
            write_seed(dir, &format!("{tag}_group_info"), &gi_bytes);
        }
        count += 2;

        // ExternalCommit join by Carol
        let (mut carol, ext_commit) = Group::<RustCryptoProvider>::join_by_external_commit(
            &gi_bytes,
            None,
            Credential::Basic(b"carol".to_vec()),
            &sc,
            caps(),
            leaf_app_dict(),
            vec![],
            vec![],
            GroupConfig::default(),
            &psk_lookup,
            &mut rng,
        )
        .expect("carol ext join");
        for dir in [&wire_dir, &struct_dir] {
            write_seed(dir, &format!("{tag}_ext_commit"), &ext_commit);
        }
        count += 1;
        for m in [&mut alice, &mut bob] {
            let ProcessedMessage::StagedCommit(st) =
                m.process_message(&ext_commit, Some(100), &psk_lookup).unwrap()
            else {
                panic!("expected ext commit");
            };
            m.merge_staged_commit(*st).unwrap();
        }

        // Public & Private Proposal (Update + SelfRemove)
        let (pub_upd, _) = bob
            .propose_update(None, None, None, vec![], false, &mut rng)
            .unwrap();
        let (priv_upd, _) = carol
            .propose_update(None, None, None, vec![], true, &mut rng)
            .unwrap();
        for dir in [&wire_dir, &struct_dir] {
            write_seed(dir, &format!("{tag}_pub_prop_upd"), &pub_upd);
            write_seed(dir, &format!("{tag}_priv_prop_upd"), &priv_upd);
        }
        count += 2;

        // Private Commit with AppDataUpdate + AppEphemeral + GCE + External PSK
        let mut exts = alice.group_context().extensions.clone();
        exts.push(Extension {
            extension_type: EXT_CUSTOM,
            extension_data: vec![1, 2, 3],
        });
        let st_rich = alice
            .create_commit_with_options(
                vec![
                    Proposal::GroupContextExtensions(exts),
                    Proposal::AppDataUpdate {
                        component_id: APP_COMP_CUSTOM,
                        op: AppDataUpdateOp::Update(vec![9, 8, 7]),
                    },
                    Proposal::AppEphemeral {
                        component_id: APP_COMP_CUSTOM,
                        data: vec![4, 5],
                    },
                    Proposal::PreSharedKey(PreSharedKeyId {
                        psk: Psk::External(b"harvest-psk".to_vec()),
                        psk_nonce: vec![0x11u8; suite.hash_len()],
                    }),
                ],
                false,
                vec![],
                true,
                Some(100),
                CommitOptions::default(),
                &psk_lookup,
                &mut rng,
            )
            .expect("rich private commit");
        let priv_commit = st_rich.commit_message.clone().unwrap();
        for dir in [&wire_dir, &struct_dir] {
            write_seed(dir, &format!("{tag}_priv_commit_rich"), &priv_commit);
        }
        count += 1;
        alice.merge_staged_commit(st_rich).unwrap();
        for m in [&mut bob, &mut carol] {
            let ProcessedMessage::StagedCommit(st) =
                m.process_message(&priv_commit, Some(100), &psk_lookup).unwrap()
            else {
                panic!("expected priv commit");
            };
            m.merge_staged_commit(*st).unwrap();
        }

        // Application messages (including out-of-order skipped slot for Snapshot v2)
        let _app0 = alice
            .create_application_message(b"harvest-msg-0", vec![], &mut rng)
            .unwrap();
        let app1 = alice
            .create_application_message(b"harvest-msg-1", vec![], &mut rng)
            .unwrap();
        for dir in [&wire_dir, &struct_dir] {
            write_seed(dir, &format!("{tag}_priv_app"), &app1);
        }
        count += 1;
        let _ = bob.process_message(&app1, Some(100), &psk_lookup).unwrap();

        // SelfRemove proposal + ReInit commit
        let (sr_wire, _) = carol.propose_self_remove(vec![], &mut rng).unwrap();
        for dir in [&wire_dir, &struct_dir] {
            write_seed(dir, &format!("{tag}_self_remove"), &sr_wire);
        }
        count += 1;

        let reinit_prop = Proposal::ReInit(ReInitProposal {
            group_id: format!("reinit-{tag}").into_bytes(),
            version: ProtocolVersion::Mls10,
            cipher_suite: suite,
            extensions: leaf_app_dict(),
        });
        let st_reinit = alice
            .create_commit(
                vec![reinit_prop],
                false,
                vec![],
                false,
                Some(100),
                &psk_lookup,
                &mut rng,
            )
            .expect("reinit commit");
        let reinit_wire = st_reinit.commit_message.clone().unwrap();
        for dir in [&wire_dir, &struct_dir] {
            write_seed(dir, &format!("{tag}_reinit_commit"), &reinit_wire);
        }
        count += 1;

        // Snapshot v2 (with past_epochs + out-of-order skipped slot)
        let snap = bob.snapshot(&SNAP_MAC_KEY).unwrap();
        write_seed(&snap_dir, &format!("{tag}_snap_v2"), &snap);
        write_seed(&struct_dir, &format!("{tag}_snap_v2"), &snap);
        count += 1;
    }

    count
}

/// Find an opcode byte `b` whose `b % 13 == choice` and `(b & mask) == mask`.
fn op_with_flags(choice: u8, mask: u8) -> u8 {
    for k in 0u8..=19 {
        if let Some(b) = k.checked_mul(13).and_then(|v| v.checked_add(choice))
            && (b & mask) == mask
        {
            return b;
        }
    }
    choice
}

fn harvest_structured_and_fast_seeds(out_root: &Path) -> usize {
    let struct_dir = out_root.join("fuzz_structured_wire");
    let fast_dir = out_root.join("fuzz_stateful_protocol_fast");
    let mut count = 0usize;

    // Curated structured_wire seeds covering all 4 suites x all 8 artifact kinds x re-signed vs corrupted
    for suite_idx in 0u8..4 {
        for kind in 0u8..8 {
            for (tag, flags) in [("signed", 0x00u8), ("corrupt", 0x3Fu8)] {
                let mut seed = vec![suite_idx, kind, flags, 0x01];
                for i in 0u8..24 {
                    seed.push(i.wrapping_mul(37).wrapping_add(suite_idx * 13 + kind * 7));
                }
                write_seed(
                    &struct_dir,
                    &format!("curated_s{suite_idx}_k{kind}_{tag}"),
                    &seed,
                );
                count += 1;
            }
        }
    }

    // Curated fast stateful seeds exercising:
    // 1) 36-64 leaf scale + ghost-parent removals + tree-less Welcomes + multi-Add batches
    // 2) Full feature matrix (SelfRemove, ExternalCommit resync, competing commits, ReInit, Branch,
    //    AppDataUpdate Update+Remove, AppEphemeral, GCE, PSK, delayed past-epoch decrypt, Snapshot v2)
    for suite_idx in 0u8..4 {
        // Deep 36+ leaf scale + passive/live removals + snapshots
        let mut scale_seed = vec![suite_idx, 0x11, 0x22, 0x33];
        for _ in 0..7 {
            scale_seed.push(op_with_flags(0, 0x60)); // batch-add 6 members (reaches 43 leaves!)
        }
        scale_seed.extend_from_slice(&[
            op_with_flags(0, 0x40), // tree-less welcome add
            5,                      // app msg
            op_with_flags(5, 0x20), // delayed app msg
            op_with_flags(1, 0x20), // remove passive leaf
            1,                      // remove live leaf
            op_with_flags(2, 0x40), // propose_update + commit
            3,                      // self-remove
            op_with_flags(4, 0x40), // external self-resync
            6,                      // external PSK
            7,                      // GCE
            8,                      // AppDataUpdate + AppEphemeral
            op_with_flags(8, 0x40), // AppDataUpdate::Remove
            9,                      // competing commits
            12,                     // delayed decrypt + snapshot restore_verified
        ]);
        write_seed(&fast_dir, &format!("curated_s{suite_idx}_scale43"), &scale_seed);
        count += 1;

        // Compact all-opcodes lifecycle (including Branch + ReInit across cipher suites!)
        let mut life_seed = vec![suite_idx, 0x44, 0x55, 0x66];
        life_seed.extend_from_slice(&[
            0,                      // add m1
            op_with_flags(0, 0x80), // private add m2
            op_with_flags(5, 0x20), // delayed app msg
            op_with_flags(2, 0x40), // propose_update + commit
            6,                      // PSK
            op_with_flags(6, 0x10), // unknown PSK skipped
            7,                      // GCE
            8,                      // AppDataUpdate + AppEphemeral
            op_with_flags(8, 0x40), // AppDataUpdate::Remove
            9,                      // competing commits
            10,                     // Branch
            op_with_flags(4, 0x40), // ExternalCommit self-resync
            4,                      // ExternalCommit new joiner
            3,                      // SelfRemove
            12,                     // delayed decrypt + Snapshot v2 restore_verified
            11,                     // ReInit (potentially rotating suite!)
            0,                      // add after ReInit
            5,                      // app msg after ReInit
            12,                     // snapshot after ReInit
        ]);
        write_seed(&fast_dir, &format!("curated_s{suite_idx}_lifecycle"), &life_seed);
        count += 1;
    }

    count
}

fn main() {
    let out_root = std::env::args()
        .nth(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("fuzz/live-corpus/harvest"));

    let live_n = harvest_live_protocol_artifacts(&out_root);
    let curated_n = harvest_structured_and_fast_seeds(&out_root);
    let ietf_n = harvest_ietf_vectors(
        Path::new("fixtures/ietf"),
        &out_root.join("fuzz_wire_roundtrip"),
        &out_root.join("fuzz_structured_wire"),
    );

    println!(
        "Harvested into {}: {live_n} live protocol artifacts, {curated_n} curated structured/stateful seeds, {ietf_n} IETF vector blobs.",
        out_root.display()
    );
}
