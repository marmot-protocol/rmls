//! Structure-aware semantic wire mutator for deep RFC 9420 validation fuzzing.
//!
//! Penetrates past Layer 1 (TLS codec) and Layer 2 (AEAD / membership tag / signature checks)
//! into Layer 3 validation in `src/commit/`, `src/proposals.rs`, `src/tree/`, `src/extensions.rs`,
//! and `src/snapshot/` by:
//! 1. Building a cached 4-member fixture per cipher suite (`0x0001`, `0x0003`, `0x0010`, `0x0020`)
//!    with valid `PublicMessage` (proposal & commit), `PrivateMessage` (proposal, commit, app),
//!    `Welcome`, `GroupInfo`, `KeyPackage`, `RatchetTree`, and `Snapshot` blobs.
//! 2. Mutating 1..=4 semantic fields (proposals, leaf capabilities, parent hashes, unmerged leaves,
//!    extensions, padding, epochs, varints, signatures/tags) with optional legitimate re-signing
//!    and re-sealing so mutated inputs reach deep RFC 9420 commit/tree/extension validators.
//! 3. Asserting zero panics and strict validate-first, mutate-last (`pre_snapshot == post_snapshot`
//!    whenever `Group::process_message` returns `Err`).
//! 4. Also mutating and replaying raw harvested `MlsMessage` / `Welcome` / `GroupInfo` /
//!    `KeyPackage` / `Snapshot` seeds directly against the active real `CryptoProvider` (`P`).

use std::sync::OnceLock;

use rand_core::Rng;
use rmls::codec::{Decode, Encode, Writer};
use rmls::commit::KeyPackageSecrets;
use rmls::crypto::{CryptoProvider, sign_with_label};
use rmls::extensions::{
    AppDataUpdateOp, COMP_APP_COMPONENTS, ComponentData, ExtensionSite, decode_dictionary,
    encode_component_list, encode_dictionary,
};
use rmls::framing::{
    FramedContent, FramedContentBody, MlsMessage, MlsMessageBody, PrivateMessage, PublicMessage,
    SenderData, protect_public_message, sign_framed_content,
};
use rmls::group::{Group, GroupConfig, ProcessedMessage, StagedCommit};
use rmls::key_schedule::ActiveEpochSecrets;
use rmls::proposals::{Proposal, ProposalOrRef, ReInitProposal};
use rmls::secret_tree::{SecretTree, apply_reuse_guard};
use rmls::snapshot::decode_snapshot;
use rmls::tree::RatchetTree;
use rmls::types::{
    Capabilities, CipherSuite, Credential, Extension, ExternalSender, GroupInfo, KeyPackage,
    LeafNode, LeafNodeSource, Lifetime, Node, PreSharedKeyId, ProtocolVersion, Psk,
    RequiredCapabilities, ResumptionPskUsage, SecretBytes, Sender, UpdatePath, Welcome, WireFormat,
};

use crate::FuzzRng;
use crate::mock_crypto::FastMockCryptoProvider;

const APP_COMP_CUSTOM: u16 = 0xFF20;
const EXT_CUSTOM: u16 = 0xFF01;
const SNAP_MAC_KEY: [u8; 32] = [0x42u8; 32];

struct ByteCursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> ByteCursor<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn next_u8(&mut self) -> u8 {
        if self.data.is_empty() {
            return 0;
        }
        let b = self.data[self.pos % self.data.len()];
        self.pos = self.pos.wrapping_add(1);
        b
    }

    fn next_u16(&mut self) -> u16 {
        u16::from_be_bytes([self.next_u8(), self.next_u8()])
    }

    fn next_u32(&mut self) -> u32 {
        u32::from_be_bytes([
            self.next_u8(),
            self.next_u8(),
            self.next_u8(),
            self.next_u8(),
        ])
    }

    fn next_bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.next_u8()).collect()
    }

    fn next_bytes_mod(&mut self, modulo: u8) -> Vec<u8> {
        let len = usize::from(self.next_u8() % modulo);
        self.next_bytes(len)
    }
}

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
        Psk::External(pid) if pid == b"struct-ext-psk" => {
            Some(SecretBytes::from_slice(&[0x5Au8; 32]))
        }
        _ => None,
    }
}

struct MockFixture {
    suite: CipherSuite,
    alice_seed: [u8; 32],
    ext_seed: [u8; 32],
    eve_seed: [u8; 32],
    bob_group: Group<FastMockCryptoProvider>,
    bob_pre_snapshot: Vec<u8>,
    alice_epoch_secrets: ActiveEpochSecrets,
    alice_secret_tree: SecretTree,
    pub_proposal: PublicMessage,
    pub_commit: PublicMessage,
    priv_commit_content: FramedContent,
    priv_commit_conf_tag: Option<Vec<u8>>,
    welcome: Welcome,
    group_info: GroupInfo,
    eve_kp: KeyPackage,
    eve_sec: KeyPackageSecrets,
    tree: RatchetTree,
}

fn build_mock_fixture(suite: CipherSuite) -> MockFixture {
    let mut rng = FuzzRng(0x57A1_0000 ^ u64::from(suite.id()));
    let mut seeds = [[0u8; 32]; 6];
    for s in &mut seeds {
        rng.fill_bytes(s);
    }
    let [alice_seed, bob_seed, carol_seed, dave_seed, eve_seed, ext_seed] = seeds;
    let lt = Lifetime {
        not_before: 1,
        not_after: 10_000_000,
    };

    // Include ExternalSenders + AppDataDictionary in initial group context extensions
    let ext_pk = FastMockCryptoProvider::sig_public_key(suite, &ext_seed);
    let mut ext_w = Writer::new();
    ext_w
        .write_vec(&[ExternalSender {
            signature_key: ext_pk,
            credential: Credential::Basic(b"ext-sender".to_vec()),
        }])
        .unwrap();
    let mut group_exts = leaf_app_dict();
    group_exts.push(Extension {
        extension_type: Extension::EXTERNAL_SENDERS,
        extension_data: ext_w.into_bytes(),
    });

    let cfg = GroupConfig {
        allow_new_member_proposals: true,
        ..GroupConfig::default()
    };

    let mut alice = Group::<FastMockCryptoProvider>::create(
        suite,
        b"struct-wire-gid".to_vec(),
        Credential::Basic(b"alice".to_vec()),
        &alice_seed,
        caps(),
        lt,
        leaf_app_dict(),
        group_exts,
        cfg,
        &mut rng,
    )
    .expect("create alice");

    // Add Bob, Carol, Dave in sequence so tree has multiple parent levels, parent hashes, and unmerged leaves
    let mut peers: Vec<Group<FastMockCryptoProvider>> = Vec::new();
    for (name, sk) in [
        (&b"bob"[..], &bob_seed),
        (&b"carol"[..], &carol_seed),
        (&b"dave"[..], &dave_seed),
    ] {
        let (kp, sec) = Group::<FastMockCryptoProvider>::create_key_package(
            suite,
            Credential::Basic(name.to_vec()),
            sk,
            caps(),
            lt,
            leaf_app_dict(),
            vec![],
            &mut rng,
        )
        .expect("kp");
        let st = alice
            .create_commit(
                vec![Proposal::Add(Box::new(kp.clone()))],
                false,
                vec![],
                false,
                Some(100),
                &psk_lookup,
                &mut rng,
            )
            .expect("add peer");
        let cw = st.commit_message.clone().unwrap();
        let w = st.welcome.clone().unwrap();
        alice.merge_staged_commit(st).unwrap();
        for p in &mut peers {
            let ProcessedMessage::StagedCommit(bst) =
                p.process_message(&cw, Some(100), &psk_lookup).unwrap()
            else {
                panic!("expected commit");
            };
            p.merge_staged_commit(*bst).unwrap();
        }
        let joined = Group::<FastMockCryptoProvider>::join_from_welcome(
            &w, &kp, &sec, None, cfg, &psk_lookup,
        )
        .expect("join peer");
        peers.push(joined);
    }

    // Have Bob do an update commit so parent hashes are populated along right subtree too
    let st_u = peers[0]
        .create_commit(vec![], false, vec![], false, Some(100), &psk_lookup, &mut rng)
        .expect("bob update");
    let cw_u = st_u.commit_message.clone().unwrap();
    peers[0].merge_staged_commit(st_u).unwrap();
    let ProcessedMessage::StagedCommit(ast) =
        alice.process_message(&cw_u, Some(100), &psk_lookup).unwrap()
    else {
        panic!("expected commit");
    };
    alice.merge_staged_commit(*ast).unwrap();

    let bob_group = peers.remove(0);
    let bob_pre_snapshot = bob_group
        .snapshot(&SNAP_MAC_KEY)
        .expect("bob pre snap")
        .as_slice()
        .to_vec();

    // Decode Alice's snapshot to obtain current epoch secrets & secret tree for re-sealing
    let alice_snap = alice.snapshot(&SNAP_MAC_KEY).expect("alice snap");
    let alice_decoded =
        decode_snapshot::<FastMockCryptoProvider>(&alice_snap, &SNAP_MAC_KEY, None, 0)
            .expect("decode alice snap");

    // Pre-build Eve's KeyPackage
    let (eve_kp, eve_sec) = Group::<FastMockCryptoProvider>::create_key_package(
        suite,
        Credential::Basic(b"eve".to_vec()),
        &eve_seed,
        caps(),
        lt,
        leaf_app_dict(),
        vec![],
        &mut rng,
    )
    .expect("eve kp");

    // Build a valid PublicMessage proposal (Alice updates own leaf)
    let mut alice_prop_clone = alice.clone();
    let (prop_wire, _) = alice_prop_clone
        .propose_update(None, None, None, vec![], false, &mut rng)
        .expect("alice propose_update");
    let MlsMessage {
        body: MlsMessageBody::PublicMessage(pub_proposal),
        ..
    } = MlsMessage::from_bytes(&prop_wire).expect("decode pub_proposal")
    else {
        panic!("expected PublicMessage proposal");
    };

    // Build a valid PublicMessage commit (Alice adds Eve + UpdatePath) + Welcome
    let mut alice_commit_clone = alice.clone();
    let st_add = alice_commit_clone
        .create_commit(
            vec![Proposal::Add(Box::new(eve_kp.clone()))],
            false,
            vec![],
            false,
            Some(100),
            &psk_lookup,
            &mut rng,
        )
        .expect("alice add eve commit");
    let commit_wire = st_add.commit_message.clone().unwrap();
    let welcome_wire = st_add.welcome.clone().unwrap();
    let MlsMessage {
        body: MlsMessageBody::PublicMessage(pub_commit),
        ..
    } = MlsMessage::from_bytes(&commit_wire).expect("decode pub_commit")
    else {
        panic!("expected PublicMessage commit");
    };
    let MlsMessage {
        body: MlsMessageBody::Welcome(welcome),
        ..
    } = MlsMessage::from_bytes(&welcome_wire).expect("decode welcome")
    else {
        panic!("expected Welcome");
    };

    // Build a valid GroupInfo exported by Alice
    let gi_wire = alice
        .export_group_info(true, true, &mut rng)
        .expect("export group info");
    let MlsMessage {
        body: MlsMessageBody::GroupInfo(group_info),
        ..
    } = MlsMessage::from_bytes(&gi_wire).expect("decode group_info")
    else {
        panic!("expected GroupInfo");
    };

    let priv_commit_content = pub_commit.content.clone();
    let priv_commit_conf_tag = pub_commit.auth.confirmation_tag.clone();
    let tree = alice.tree().clone();

    MockFixture {
        suite,
        alice_seed,
        ext_seed,
        eve_seed,
        bob_group,
        bob_pre_snapshot,
        alice_epoch_secrets: alice_decoded.epoch_secrets,
        alice_secret_tree: alice_decoded.secret_tree,
        pub_proposal: *pub_proposal,
        pub_commit: *pub_commit,
        priv_commit_content,
        priv_commit_conf_tag,
        welcome: *welcome,
        group_info: *group_info,
        eve_kp,
        eve_sec,
        tree,
    }
}

fn mock_fixtures() -> &'static [MockFixture; 4] {
    static FIX: OnceLock<[MockFixture; 4]> = OnceLock::new();
    FIX.get_or_init(|| {
        [
            build_mock_fixture(CipherSuite::ALL[0]),
            build_mock_fixture(CipherSuite::ALL[1]),
            build_mock_fixture(CipherSuite::ALL[2]),
            build_mock_fixture(CipherSuite::ALL[3]),
        ]
    })
}

/// Assert `Group::process_message` never panics and strictly preserves live state on `Err`.
fn process_and_assert_no_corruption(fix: &MockFixture, wire: &[u8]) {
    let mut bob = fix.bob_group.clone();
    let res = bob.process_message(wire, Some(100), &psk_lookup);
    if res.is_err() {
        assert_eq!(bob.epoch(), fix.bob_group.epoch());
        assert_eq!(bob.tree_hash(), fix.bob_group.tree_hash());
        assert_eq!(bob.revision(), fix.bob_group.revision());
        let post_snap = bob.snapshot(&SNAP_MAC_KEY).expect("post snap");
        assert_eq!(
            post_snap.as_slice(),
            fix.bob_pre_snapshot.as_slice(),
            "validate-first, mutate-last violated: rejected wire mutated live Group state!"
        );
    } else if let Ok(ProcessedMessage::StagedCommit(st)) = res {
        let _ = bob.merge_staged_commit(*st);
    }
}

fn mutate_extensions(exts: &mut Vec<Extension>, cur: &mut ByteCursor<'_>) {
    match cur.next_u8() % 7 {
        0 => {
            // Duplicate existing extension
            if let Some(first) = exts.first().cloned() {
                exts.push(first);
            }
        }
        1 => {
            // Inject GREASE extension (0x0A0A)
            exts.push(Extension {
                extension_type: 0x0A0A,
                extension_data: cur.next_bytes(4),
            });
        }
        2 => {
            // Inject unknown / unsupported extension
            let ty = 0xFE00 | u16::from(cur.next_u8());
            exts.push(Extension {
                extension_type: ty,
                extension_data: cur.next_bytes_mod(16),
            });
        }
        3 => {
            // Drop AppDataDictionary (invalid in GCE!)
            exts.retain(|e| e.extension_type != Extension::APP_DATA_DICTIONARY);
        }
        4 => {
            // Corrupt AppDataDictionary payload
            if let Some(e) = exts
                .iter_mut()
                .find(|e| e.extension_type == Extension::APP_DATA_DICTIONARY)
            {
                let mut d = e.extension_data.clone();
                if !d.is_empty() {
                    let idx = usize::from(cur.next_u8()) % d.len();
                    d[idx] ^= cur.next_u8() | 1;
                }
                e.extension_data = d;
            }
        }
        5 => {
            // Inject RequiredCapabilities demanding an unsupported extension/proposal/credential
            let rc = RequiredCapabilities {
                extension_types: vec![0xFF99],
                proposal_types: vec![0xFF98],
                credential_types: vec![Credential::X509_TYPE],
            };
            if let Ok(bytes) = rc.to_bytes() {
                exts.push(Extension {
                    extension_type: Extension::REQUIRED_CAPABILITIES,
                    extension_data: bytes,
                });
            }
        }
        _ => {
            // Inject malformed RatchetTree or ExternalPub extension
            let ty = if (cur.next_u8() & 1) == 0 {
                Extension::RATCHET_TREE
            } else {
                Extension::EXTERNAL_PUB
            };
            exts.push(Extension {
                extension_type: ty,
                extension_data: cur.next_bytes_mod(32),
            });
        }
    }
}

fn mutate_leaf_node(
    leaf: &mut LeafNode,
    fix: &MockFixture,
    cur: &mut ByteCursor<'_>,
    resign_seed: Option<&[u8; 32]>,
    leaf_idx_for_tbs: Option<u32>,
) {
    let n_muts = 1 + usize::from(cur.next_u8() % 3);
    for _ in 0..n_muts {
        match cur.next_u8() % 11 {
            0 => {
                // Corrupt capabilities versions/suites
                leaf.capabilities.versions.clear();
            }
            1 => {
                // Drop current cipher suite from capabilities
                leaf.capabilities
                    .cipher_suites
                    .retain(|&s| s != fix.suite.id());
            }
            2 => {
                // Duplicate or GREASE capability entries
                leaf.capabilities.extensions.push(0x0A0A);
                leaf.capabilities.proposals.push(0x0A0A);
            }
            3 => {
                // Flip leaf_node_source (KeyPackage <-> Update <-> Commit with mutated parent_hash)
                leaf.leaf_node_source = match cur.next_u8() % 3 {
                    0 => LeafNodeSource::KeyPackage(Lifetime {
                        not_before: 500,
                        not_after: 100, // inverted / expired!
                    }),
                    1 => LeafNodeSource::Update,
                    _ => LeafNodeSource::Commit(cur.next_bytes_mod(64)),
                };
            }
            4 => {
                // Expired lifetime
                leaf.leaf_node_source = LeafNodeSource::KeyPackage(Lifetime {
                    not_before: 1,
                    not_after: 50,
                });
            }
            5 => {
                // Reuse an existing encryption key from the tree (DuplicateKeyInTree)
                if let Some(other) = fix.bob_group.tree().leaf(1) {
                    leaf.encryption_key = other.encryption_key.clone();
                }
            }
            6 => {
                // Reuse an existing signature key from the tree (DuplicateKeyInTree)
                if let Some(other) = fix.bob_group.tree().leaf(1) {
                    leaf.signature_key = other.signature_key.clone();
                }
            }
            7 => {
                // Corrupt encryption key bytes or length (small-order / invalid ML-KEM coeff / wrong len)
                match cur.next_u8() % 3 {
                    0 => leaf.encryption_key.fill(0),
                    1 => leaf.encryption_key.truncate(leaf.encryption_key.len() / 2),
                    _ => {
                        if !leaf.encryption_key.is_empty() {
                            let idx = usize::from(cur.next_u8()) % leaf.encryption_key.len();
                            leaf.encryption_key[idx] = 0xFF;
                        }
                    }
                }
            }
            8 => {
                // Corrupt signature key bytes or length
                if (cur.next_u8() & 1) == 0 {
                    leaf.signature_key.fill(0);
                } else {
                    leaf.signature_key.truncate(8);
                }
            }
            9 => mutate_extensions(&mut leaf.extensions, cur),
            _ => {
                // Drop draft-11 proposals support from capabilities
                leaf.capabilities.proposals.clear();
            }
        }
    }
    if let Some(seed) = resign_seed
        && let Ok(tbs) = leaf.encode_tbs(Some(fix.bob_group.group_id()), leaf_idx_for_tbs)
    {
        let mut rng = FuzzRng(u64::from(cur.next_u32()));
        if let Ok(sig) = sign_with_label::<FastMockCryptoProvider>(
            fix.suite,
            seed,
            b"LeafNodeTBS",
            &tbs,
            &mut rng,
        ) {
            leaf.signature = sig;
        }
    }
}

fn build_mutated_proposal(fix: &MockFixture, cur: &mut ByteCursor<'_>) -> Proposal {
    match cur.next_u8() % 11 {
        0 => {
            let mut kp = fix.eve_kp.clone();
            mutate_leaf_node(&mut kp.leaf_node, fix, cur, Some(&fix.eve_seed), None);
            if (cur.next_u8() & 1) != 0 {
                kp.init_key = kp.leaf_node.encryption_key.clone(); // RFC 9420 §10.1 init_key == encryption_key forbidden!
            }
            if let Ok(tbs) = kp.encode_tbs() {
                let mut rng = FuzzRng(u64::from(cur.next_u32()));
                if let Ok(sig) = sign_with_label::<FastMockCryptoProvider>(
                    fix.suite,
                    &fix.eve_seed,
                    b"KeyPackageTBS",
                    &tbs,
                    &mut rng,
                ) {
                    kp.signature = sig;
                }
            }
            Proposal::Add(Box::new(kp))
        }
        1 => {
            let mut leaf = fix.bob_group.tree().leaf(0).unwrap().clone();
            leaf.leaf_node_source = LeafNodeSource::Update;
            mutate_leaf_node(&mut leaf, fix, cur, Some(&fix.alice_seed), Some(0));
            Proposal::Update(Box::new(leaf))
        }
        2 => {
            // Remove leaf (self=0, valid peer=1..3, or out-of-bounds)
            let target = match cur.next_u8() % 4 {
                0 => 0,
                1 => 1,
                2 => 99,
                _ => u32::MAX,
            };
            Proposal::Remove(target)
        }
        3 => {
            // PreSharedKey (external or resumption, valid or invalid nonce/epoch/usage)
            let psk = match cur.next_u8() % 3 {
                0 => Psk::External(b"struct-ext-psk".to_vec()),
                1 => Psk::External(b"unknown-psk".to_vec()),
                _ => Psk::Resumption {
                    usage: match cur.next_u8() % 3 {
                        0 => ResumptionPskUsage::Application,
                        1 => ResumptionPskUsage::Reinit,
                        _ => ResumptionPskUsage::Branch,
                    },
                    psk_group_id: fix.bob_group.group_id().to_vec(),
                    psk_epoch: u64::from(cur.next_u8() % 8),
                },
            };
            let nonce_len = match cur.next_u8() % 3 {
                0 => fix.suite.hash_len(),
                1 => 0,
                _ => 7,
            };
            Proposal::PreSharedKey(PreSharedKeyId {
                psk,
                psk_nonce: cur.next_bytes(nonce_len),
            })
        }
        4 => {
            // ReInit (same group_id, empty group_id, or mutated extensions)
            let gid = match cur.next_u8() % 3 {
                0 => vec![],
                1 => fix.bob_group.group_id().to_vec(),
                _ => b"new-reinit-gid".to_vec(),
            };
            let mut exts = leaf_app_dict();
            mutate_extensions(&mut exts, cur);
            Proposal::ReInit(ReInitProposal {
                group_id: gid,
                version: ProtocolVersion::Mls10,
                cipher_suite: CipherSuite::ALL[usize::from(cur.next_u8()) % 4],
                extensions: exts,
            })
        }
        5 => Proposal::ExternalInit(cur.next_bytes_mod(64)),
        6 => {
            let mut exts = fix.bob_group.group_context().extensions.clone();
            mutate_extensions(&mut exts, cur);
            Proposal::GroupContextExtensions(exts)
        }
        7 => {
            // AppDataUpdate (0, GREASE, custom, Update/Remove, bad component payload)
            let cid = match cur.next_u8() % 5 {
                0 => 0,
                1 => 0x0A0A,
                2 => COMP_APP_COMPONENTS,
                3 => APP_COMP_CUSTOM,
                _ => 0xFF55,
            };
            let op = if (cur.next_u8() & 1) == 0 {
                AppDataUpdateOp::Update(cur.next_bytes_mod(16))
            } else {
                AppDataUpdateOp::Remove
            };
            Proposal::AppDataUpdate {
                component_id: cid,
                op,
            }
        }
        8 => {
            let cid = match cur.next_u8() % 4 {
                0 => 0,
                1 => 0x2A2A,
                2 => APP_COMP_CUSTOM,
                _ => 0xFF66,
            };
            Proposal::AppEphemeral {
                component_id: cid,
                data: cur.next_bytes_mod(16),
            }
        }
        9 => Proposal::SelfRemove,
        _ => {
            // Duplicate valid Add of Eve
            Proposal::Add(Box::new(fix.eve_kp.clone()))
        }
    }
}

fn mutate_update_path(path: &mut UpdatePath, fix: &MockFixture, cur: &mut ByteCursor<'_>) {
    match cur.next_u8() % 6 {
        0 => mutate_leaf_node(&mut path.leaf_node, fix, cur, Some(&fix.alice_seed), Some(0)),
        1 => {
            // Truncate UpdatePath nodes
            path.nodes.pop();
        }
        2 => {
            // Duplicate a node in UpdatePath
            if let Some(last) = path.nodes.last().cloned() {
                path.nodes.push(last);
            }
        }
        3 => {
            // Mismatch encrypted_path_secret count
            if let Some(n) = path.nodes.first_mut() {
                if (cur.next_u8() & 1) == 0 {
                    n.encrypted_path_secret.pop();
                } else if let Some(ct) = n.encrypted_path_secret.first().cloned() {
                    n.encrypted_path_secret.push(ct);
                }
            }
        }
        4 => {
            // Corrupt HPKE kem_output or ciphertext
            if let Some(n) = path.nodes.first_mut()
                && let Some(ct) = n.encrypted_path_secret.first_mut()
            {
                if (cur.next_u8() & 1) == 0 && !ct.kem_output.is_empty() {
                    ct.kem_output[0] ^= 0xFF;
                } else if !ct.ciphertext.is_empty() {
                    ct.ciphertext[0] ^= 0xFF;
                }
            }
        }
        _ => {
            // Corrupt parent node encryption_key (duplicate or wrong length)
            if let Some(n) = path.nodes.first_mut() {
                if (cur.next_u8() & 1) == 0 {
                    n.encryption_key = fix.bob_group.tree().leaf(1).unwrap().encryption_key.clone();
                } else {
                    n.encryption_key.truncate(8);
                }
            }
        }
    }
}

/// Clone `tree`'s nodes, apply a semantic tree mutation, and encode to RFC 9420 `RatchetTree` wire bytes.
fn mutate_tree_to_wire(tree: &RatchetTree, cur: &mut ByteCursor<'_>) -> Option<Vec<u8>> {
    let mut nodes: Vec<Option<Node>> = tree
        .nodes()
        .iter()
        .map(|slot| slot.as_deref().cloned())
        .collect();
    if nodes.is_empty() {
        return None;
    }
    let idx = usize::from(cur.next_u8()) % nodes.len();
    match cur.next_u8() % 8 {
        0 => {
            // Corrupt parent_hash on a parent node
            for n in nodes.iter_mut().flatten() {
                if let Node::Parent(p) = n {
                    p.parent_hash = cur.next_bytes_mod(48);
                    break;
                }
            }
        }
        1 => {
            // Mutate unmerged_leaves: out-of-subtree, out-of-bounds, duplicate, unsorted
            for n in nodes.iter_mut().flatten() {
                if let Node::Parent(p) = n {
                    p.unmerged_leaves = match cur.next_u8() % 4 {
                        0 => vec![2, 1],
                        1 => vec![1, 1],
                        2 => vec![99],
                        _ => vec![0, 3],
                    };
                    break;
                }
            }
        }
        2 => {
            // Blank a node
            nodes[idx] = None;
        }
        3 => {
            // Blank right half of tree (EmptyRightHalfTree)
            let half = nodes.len() / 2;
            for slot in nodes.iter_mut().skip(half) {
                *slot = None;
            }
        }
        4 => {
            // Place Leaf at odd index or Parent at even index
            if nodes.len() >= 2 {
                nodes.swap(0, 1);
            }
        }
        5 => {
            // Duplicate encryption key across two leaves
            let k = nodes[0].as_ref().and_then(|n| match n {
                Node::Leaf(l) => Some(l.encryption_key.clone()),
                _ => None,
            });
            if let Some(key) = k
                && let Some(Some(Node::Leaf(l))) = nodes.get_mut(2)
            {
                l.encryption_key = key;
            }
        }
        6 => {
            // Non-power-of-two tree length
            nodes.push(None);
            nodes.push(None);
        }
        _ => {
            // Corrupt leaf signature
            if let Some(Some(Node::Leaf(l))) = nodes.get_mut(0)
                && !l.signature.is_empty()
            {
                l.signature[0] ^= 0x40;
            }
        }
    }
    let mut inner = Writer::new();
    for slot in &nodes {
        inner.write_option(slot, |n, w| n.encode(w)).ok()?;
    }
    let mut outer = Writer::new();
    outer.write_opaque(inner.as_slice()).ok()?;
    Some(outer.into_bytes())
}

/// Optional wire-level varint / truncation / trailing-byte corruption on an encoded blob.
fn maybe_corrupt_wire(mut wire: Vec<u8>, cur: &mut ByteCursor<'_>) -> Vec<u8> {
    match cur.next_u8() % 8 {
        0..=4 => wire, // Keep well-formed TLS encoding most of the time so Layer 3 runs!
        5 => {
            // Append trailing byte
            wire.push(cur.next_u8());
            wire
        }
        6 => {
            // Truncate 1..8 bytes
            let cut = 1 + usize::from(cur.next_u8() % 8);
            wire.truncate(wire.len().saturating_sub(cut));
            wire
        }
        _ => {
            // Flip a byte (can hit varint prefixes, lengths, or tags)
            if !wire.is_empty() {
                let idx = usize::from(cur.next_u16()) % wire.len();
                wire[idx] ^= cur.next_u8() | 1;
            }
            wire
        }
    }
}

fn resign_public_message(
    fix: &MockFixture,
    content: FramedContent,
    conf_tag: Option<Vec<u8>>,
    signer_seed: &[u8; 32],
    corrupt_sig_or_tag: u8,
    cur: &mut ByteCursor<'_>,
) -> Option<Vec<u8>> {
    let gc = fix.bob_group.group_context();
    let mut rng = FuzzRng(u64::from(cur.next_u32()));
    let mut auth = sign_framed_content::<FastMockCryptoProvider>(
        fix.suite,
        WireFormat::PublicMessage,
        content,
        Some(gc),
        conf_tag,
        signer_seed,
        &mut rng,
    )
    .ok()?;
    if (corrupt_sig_or_tag & 1) != 0 && !auth.auth.signature.is_empty() {
        auth.auth.signature[0] ^= 0x80;
    }
    let mk = if matches!(auth.content.sender, Sender::Member(_)) {
        Some(fix.alice_epoch_secrets.membership_key.as_slice())
    } else {
        None
    };
    let mut pm =
        protect_public_message::<FastMockCryptoProvider>(fix.suite, auth, gc, mk).ok()?;
    if (corrupt_sig_or_tag & 2) != 0
        && let Some(ref mut mt) = pm.membership_tag
        && !mt.is_empty()
    {
        mt[0] ^= 0x01;
    }
    MlsMessage {
        version: ProtocolVersion::Mls10,
        body: MlsMessageBody::PublicMessage(Box::new(pm)),
    }
    .to_bytes()
    .ok()
}

fn reseal_private_message(
    fix: &MockFixture,
    content: FramedContent,
    conf_tag: Option<Vec<u8>>,
    signer_seed: &[u8; 32],
    padding: &[u8],
    corrupt_bits: u8,
    cur: &mut ByteCursor<'_>,
) -> Option<Vec<u8>> {
    let gc = fix.bob_group.group_context();
    let mut rng = FuzzRng(u64::from(cur.next_u32()));
    let mut auth = sign_framed_content::<FastMockCryptoProvider>(
        fix.suite,
        WireFormat::PrivateMessage,
        content,
        Some(gc),
        conf_tag,
        signer_seed,
        &mut rng,
    )
    .ok()?;
    if (corrupt_bits & 1) != 0 && !auth.auth.signature.is_empty() {
        auth.auth.signature[0] ^= 0x01;
    }

    let ct_type = auth.content.content_type();
    let mut st = fix.alice_secret_tree.clone();
    let (generation, gk) = st
        .next_send_key::<FastMockCryptoProvider>(0, ct_type)
        .ok()?;
    let rg = [
        cur.next_u8(),
        cur.next_u8(),
        cur.next_u8(),
        cur.next_u8(),
    ];
    let nonce = apply_reuse_guard(gk.nonce.as_array(), &rg);

    let mut pt = Writer::new();
    auth.content.body.encode_body(&mut pt).ok()?;
    auth.auth.encode_for(ct_type, &mut pt).ok()?;
    pt.write_bytes(padding);

    let mut aad = Writer::new();
    aad.write_opaque(&auth.content.group_id).ok()?;
    aad.write_u64(auth.content.epoch);
    ct_type.encode(&mut aad).ok()?;
    aad.write_opaque(&auth.content.authenticated_data).ok()?;

    let ct = FastMockCryptoProvider::aead_seal(
        fix.suite,
        gk.key.as_slice(),
        nonce.as_slice(),
        aad.as_slice(),
        pt.as_slice(),
    )
    .ok()?;

    let sd_gk = SecretTree::sender_data_key_nonce::<FastMockCryptoProvider>(
        fix.suite,
        fix.alice_epoch_secrets.sender_data_secret.as_slice(),
        &ct,
    )
    .ok()?;
    let mut sd_aad = Writer::new();
    sd_aad.write_opaque(&auth.content.group_id).ok()?;
    sd_aad.write_u64(auth.content.epoch);
    ct_type.encode(&mut sd_aad).ok()?;

    let sd_leaf = if (corrupt_bits & 2) != 0 {
        // Test own-ratchet or out-of-bounds leaf index in SenderData
        if (cur.next_u8() & 1) == 0 { 1 } else { 99 }
    } else {
        0
    };
    let enc_sd = FastMockCryptoProvider::aead_seal(
        fix.suite,
        sd_gk.key.as_slice(),
        sd_gk.nonce.as_slice(),
        sd_aad.as_slice(),
        &SenderData {
            leaf_index: sd_leaf,
            generation,
            reuse_guard: rg,
        }
        .to_bytes()
        .ok()?,
    )
    .ok()?;

    MlsMessage {
        version: ProtocolVersion::Mls10,
        body: MlsMessageBody::PrivateMessage(Box::new(PrivateMessage {
            group_id: auth.content.group_id,
            epoch: auth.content.epoch,
            content_type: ct_type,
            authenticated_data: auth.content.authenticated_data,
            encrypted_sender_data: enc_sd,
            ciphertext: ct,
        })),
    }
    .to_bytes()
    .ok()
}

/// Exercise raw harvested wire/snapshot blobs directly against the active real `CryptoProvider`.
fn fuzz_raw_wire_with_real_provider<P: CryptoProvider>(data: &[u8]) {
    if data.is_empty() {
        return;
    }
    let suite = CipherSuite::ALL[(data[0] as usize) % 4];

    if let Ok(mut msg) = MlsMessage::from_bytes(data) {
        let re = msg.to_bytes().expect("valid MlsMessage must re-encode");
        assert_eq!(re, data);
        // Apply a semantic mutation to the decoded message and verify re-encode + parse never panics
        match &mut msg.body {
            MlsMessageBody::PublicMessage(pm) => {
                pm.content.epoch = pm.content.epoch.wrapping_add(1);
                if let FramedContentBody::Proposal(p) = &pm.content.body {
                    let _ = p.validate_syntax();
                }
            }
            MlsMessageBody::PrivateMessage(pm) => {
                pm.epoch = pm.epoch.wrapping_add(1);
            }
            MlsMessageBody::Welcome(w) => {
                w.secrets.reverse();
            }
            MlsMessageBody::GroupInfo(gi) => {
                gi.group_context.epoch = gi.group_context.epoch.wrapping_add(1);
                let _ = rmls::extensions::validate_extensions(
                    &gi.extensions,
                    ExtensionSite::GroupInfo,
                );
            }
            MlsMessageBody::KeyPackage(kp) => {
                let _ = rmls::commit::validate_key_package::<P>(
                    kp.cipher_suite,
                    kp,
                    &[],
                    Some(100),
                );
                kp.leaf_node.capabilities.versions.clear();
                let _ = rmls::commit::validate_key_package::<P>(
                    kp.cipher_suite,
                    kp,
                    &[],
                    Some(100),
                );
            }
        }
        if let Ok(mutated) = msg.to_bytes() {
            let _ = MlsMessage::from_bytes(&mutated);
        }
    }

    if let Ok(tree) = RatchetTree::decode_wire(data) {
        let _ = tree.validate::<P>(suite, b"struct-wire-gid");
        let mut cur = ByteCursor::new(data);
        if let Some(mutated_wire) = mutate_tree_to_wire(&tree, &mut cur)
            && let Ok(mutated_tree) = RatchetTree::decode_wire(&mutated_wire)
        {
            let _ = mutated_tree.validate::<P>(suite, b"struct-wire-gid");
        }
    }

    if data.len() > 36 && (&data[..4] == b"RMLS" || &data[..4] == b"RMSC") {
        let payload = &data[..data.len() - 32];
        if let Ok(mac) = P::hmac_sha256_chunks(&SNAP_MAC_KEY, &[payload, &0u64.to_be_bytes()]) {
            let mut signed = Vec::with_capacity(payload.len() + 32);
            signed.extend_from_slice(payload);
            signed.extend_from_slice(&mac);
            let _ = Group::<P>::restore_verified(&signed, &SNAP_MAC_KEY, None, 0, 0);
            let _ = StagedCommit::<P>::import_verified(&signed, &SNAP_MAC_KEY, &[], 0);
        }
    }
}

/// Entrypoint called by `fuzz_targets/fuzz_structured_wire.rs`.
pub fn run_structured_wire_fuzz<P: CryptoProvider>(data: &[u8]) {
    if data.len() < 4 {
        return;
    }

    // 1. Direct decode/mutate/validate on raw/harvested corpus blobs using the active real provider
    fuzz_raw_wire_with_real_provider::<P>(data);

    // 2. Structure-aware semantic mutation on cached multi-member fixture (reaches Layer 3!)
    let mut cur = ByteCursor::new(data);
    let suite_idx = usize::from(cur.next_u8()) % 4;
    let artifact_kind = cur.next_u8() % 8;
    let flags = cur.next_u8();
    let corrupt_bits = if (flags & 0x01) != 0 {
        cur.next_u8() & 0x03
    } else {
        0 // Keep valid signature/tag so mutation reaches deep RFC 9420 validation!
    };
    let fix = &mock_fixtures()[suite_idx];

    match artifact_kind {
        0 => {
            // Mutated PublicMessage Proposal (member, external sender, or new_member_proposal)
            let mut content = fix.pub_proposal.content.clone();
            let prop = build_mutated_proposal(fix, &mut cur);
            content.body = FramedContentBody::Proposal(Box::new(prop));
            let signer_seed = match cur.next_u8() % 4 {
                0 => {
                    content.sender = Sender::Member(0);
                    &fix.alice_seed
                }
                1 => {
                    content.sender = Sender::External(0);
                    &fix.ext_seed
                }
                2 => {
                    content.sender = Sender::NewMemberProposal;
                    &fix.eve_seed
                }
                _ => {
                    content.sender = Sender::Member(u32::from(cur.next_u8() % 8));
                    &fix.alice_seed
                }
            };
            if (flags & 0x02) != 0 {
                content.epoch = match cur.next_u8() % 4 {
                    0 => 0,
                    1 => content.epoch.saturating_sub(1),
                    2 => content.epoch.saturating_add(1),
                    _ => u64::MAX,
                };
            }
            if (flags & 0x04) != 0 {
                content.group_id.push(0xEE);
            }
            if let Some(wire) =
                resign_public_message(fix, content, None, signer_seed, corrupt_bits, &mut cur)
            {
                let wire = maybe_corrupt_wire(wire, &mut cur);
                process_and_assert_no_corruption(fix, &wire);
            }
        }
        1 => {
            // Mutated PublicMessage Commit (proposals, conflicting combos, UpdatePath, confirmation_tag)
            let mut content = fix.pub_commit.content.clone();
            let FramedContentBody::Commit(ref mut commit) = content.body else {
                return;
            };
            let n_muts = 1 + usize::from(cur.next_u8() % 4);
            for _ in 0..n_muts {
                match cur.next_u8() % 6 {
                    0 => {
                        let p = build_mutated_proposal(fix, &mut cur);
                        commit.proposals.push(ProposalOrRef::Proposal(Box::new(p)));
                    }
                    1 => {
                        // Dangling ProposalRef
                        commit
                            .proposals
                            .push(ProposalOrRef::Reference(cur.next_bytes(fix.suite.hash_len())));
                    }
                    2 => {
                        // Drop UpdatePath (MissingUpdatePath!)
                        commit.path = None;
                    }
                    3 => {
                        if let Some(ref mut path) = commit.path {
                            mutate_update_path(path, fix, &mut cur);
                        }
                    }
                    4 => {
                        // Replace proposals with conflicting pairs (e.g. Remove + Update same leaf, or ReInit + Add)
                        commit.proposals.clear();
                        let p1 = build_mutated_proposal(fix, &mut cur);
                        let p2 = build_mutated_proposal(fix, &mut cur);
                        commit.proposals.push(ProposalOrRef::Proposal(Box::new(p1)));
                        commit.proposals.push(ProposalOrRef::Proposal(Box::new(p2)));
                    }
                    _ => {
                        // Test NewMemberCommit sender with mutated Commit
                        content.sender = Sender::NewMemberCommit;
                    }
                }
            }
            let mut conf_tag = fix.pub_commit.auth.confirmation_tag.clone();
            if (flags & 0x08) != 0
                && let Some(ref mut ct) = conf_tag
                && !ct.is_empty()
            {
                ct[0] ^= 0x55;
            }
            if let Some(wire) = resign_public_message(
                fix,
                content,
                conf_tag,
                &fix.alice_seed,
                corrupt_bits,
                &mut cur,
            ) {
                let wire = maybe_corrupt_wire(wire, &mut cur);
                process_and_assert_no_corruption(fix, &wire);
            }
        }
        2 => {
            // Mutated PrivateMessage Proposal or Commit (tests SelfRemove-in-PrivateMessage,
            // nonzero padding zero-burn, and deep Commit validation under PrivateMessage)
            let is_commit = (cur.next_u8() & 1) != 0;
            let mut content = if is_commit {
                fix.priv_commit_content.clone()
            } else {
                let mut c = fix.pub_proposal.content.clone();
                c.body = FramedContentBody::Proposal(Box::new(build_mutated_proposal(fix, &mut cur)));
                c
            };
            let conf_tag = if is_commit {
                if let FramedContentBody::Commit(ref mut cm) = content.body {
                    let p = build_mutated_proposal(fix, &mut cur);
                    cm.proposals.push(ProposalOrRef::Proposal(Box::new(p)));
                    if (flags & 0x04) != 0 {
                        cm.path = None;
                    } else if let Some(ref mut path) = cm.path {
                        mutate_update_path(path, fix, &mut cur);
                    }
                }
                fix.priv_commit_conf_tag.clone()
            } else {
                None
            };
            let pad = if (flags & 0x10) != 0 {
                vec![0, 0, cur.next_u8() | 1] // NonzeroPadding!
            } else {
                vec![0; usize::from(cur.next_u8() % 8)]
            };
            if let Some(wire) = reseal_private_message(
                fix,
                content,
                conf_tag,
                &fix.alice_seed,
                &pad,
                corrupt_bits,
                &mut cur,
            ) {
                let wire = maybe_corrupt_wire(wire, &mut cur);
                process_and_assert_no_corruption(fix, &wire);
            }
        }
        3 => {
            // Mutated PrivateMessage Application (NonzeroPadding, wrong epoch, own-ratchet, AAD)
            let mut content = FramedContent {
                group_id: fix.bob_group.group_id().to_vec(),
                epoch: fix.bob_group.epoch(),
                sender: Sender::Member(0),
                authenticated_data: cur.next_bytes_mod(16),
                body: FramedContentBody::Application(cur.next_bytes_mod(32)),
            };
            if (flags & 0x02) != 0 {
                content.epoch = content.epoch.saturating_sub(1);
            }
            let pad_len = 1 + usize::from(cur.next_u8() % 12);
            let mut pad = vec![0u8; pad_len];
            if (flags & 0x04) != 0 {
                let nz_idx = usize::from(cur.next_u8()) % pad_len;
                pad[nz_idx] = cur.next_u8() | 1;
            }
            if let Some(wire) = reseal_private_message(
                fix,
                content,
                None,
                &fix.alice_seed,
                &pad,
                corrupt_bits,
                &mut cur,
            ) {
                let wire = maybe_corrupt_wire(wire, &mut cur);
                process_and_assert_no_corruption(fix, &wire);
            }
        }
        4 => {
            // Mutated Welcome + optional out-of-band mutated RatchetTree
            let mut w = fix.welcome.clone();
            match cur.next_u8() % 5 {
                0 => w.cipher_suite = CipherSuite::ALL[(suite_idx + 1) % 4],
                1 => w.secrets.clear(),
                2 => {
                    if let Some(s) = w.secrets.first_mut()
                        && !s.encrypted_group_secrets.ciphertext.is_empty()
                    {
                        s.encrypted_group_secrets.ciphertext[0] ^= 0xFF;
                    }
                }
                3 => {
                    if !w.encrypted_group_info.is_empty() {
                        let idx = usize::from(cur.next_u8()) % w.encrypted_group_info.len();
                        w.encrypted_group_info[idx] ^= 0x01;
                    }
                }
                _ => {
                    if let Some(s) = w.secrets.first_mut() {
                        s.new_member = cur.next_bytes(fix.suite.hash_len());
                    }
                }
            }
            let oob_tree = if (flags & 0x08) != 0 {
                mutate_tree_to_wire(&fix.tree, &mut cur)
                    .and_then(|tb| RatchetTree::decode_wire(&tb).ok())
            } else {
                None
            };
            let w_msg = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::Welcome(Box::new(w)),
            };
            if let Ok(wire) = w_msg.to_bytes() {
                let wire = maybe_corrupt_wire(wire, &mut cur);
                let _ = Group::<FastMockCryptoProvider>::join_from_welcome(
                    &wire,
                    &fix.eve_kp,
                    &fix.eve_sec,
                    oob_tree,
                    GroupConfig::default(),
                    &psk_lookup,
                );
            }
        }
        5 => {
            // Mutated GroupInfo (extensions, tree, confirmation_tag, signer, optionally re-signed)
            let mut gi = fix.group_info.clone();
            match cur.next_u8() % 6 {
                0 => mutate_extensions(&mut gi.extensions, &mut cur),
                1 => mutate_extensions(&mut gi.group_context.extensions, &mut cur),
                2 => {
                    // Replace inline RatchetTree extension with mutated tree
                    if let Some(tb) = mutate_tree_to_wire(&fix.tree, &mut cur) {
                        gi.extensions
                            .retain(|e| e.extension_type != Extension::RATCHET_TREE);
                        gi.extensions.push(Extension {
                            extension_type: Extension::RATCHET_TREE,
                            extension_data: tb,
                        });
                    }
                }
                3 => gi.signer = u32::from(cur.next_u8() % 16),
                4 => gi.group_context.tree_hash = cur.next_bytes(fix.suite.hash_len()),
                _ => {
                    if !gi.confirmation_tag.is_empty() {
                        gi.confirmation_tag[0] ^= 0xFF;
                    }
                }
            }
            if corrupt_bits == 0
                && let Ok(tbs) = gi.encode_tbs()
            {
                let mut rng = FuzzRng(u64::from(cur.next_u32()));
                if let Ok(sig) = sign_with_label::<FastMockCryptoProvider>(
                    fix.suite,
                    &fix.alice_seed,
                    b"GroupInfoTBS",
                    &tbs,
                    &mut rng,
                ) {
                    gi.signature = sig;
                }
            }
            let gi_msg = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::GroupInfo(Box::new(gi)),
            };
            if let Ok(wire) = gi_msg.to_bytes() {
                let wire = maybe_corrupt_wire(wire, &mut cur);
                let mut rng = FuzzRng(u64::from(cur.next_u32()));
                let _ = Group::<FastMockCryptoProvider>::join_by_external_commit(
                    &wire,
                    None,
                    Credential::Basic(b"ext-joiner".to_vec()),
                    &fix.eve_seed,
                    caps(),
                    leaf_app_dict(),
                    vec![],
                    vec![],
                    GroupConfig::default(),
                    &psk_lookup,
                    &mut rng,
                );
            }
        }
        6 => {
            // Mutated KeyPackage (init_key, capabilities, extensions, lifetime, re-signed)
            let mut kp = fix.eve_kp.clone();
            mutate_leaf_node(
                &mut kp.leaf_node,
                fix,
                &mut cur,
                (corrupt_bits == 0).then_some(&fix.eve_seed),
                None,
            );
            match cur.next_u8() % 4 {
                0 => mutate_extensions(&mut kp.extensions, &mut cur),
                1 => kp.init_key = kp.leaf_node.encryption_key.clone(),
                2 => kp.cipher_suite = CipherSuite::ALL[(suite_idx + 1) % 4],
                _ => kp.init_key = cur.next_bytes_mod(64),
            }
            if corrupt_bits == 0
                && let Ok(tbs) = kp.encode_tbs()
            {
                let mut rng = FuzzRng(u64::from(cur.next_u32()));
                if let Ok(sig) = sign_with_label::<FastMockCryptoProvider>(
                    fix.suite,
                    &fix.eve_seed,
                    b"KeyPackageTBS",
                    &tbs,
                    &mut rng,
                ) {
                    kp.signature = sig;
                }
            }
            let _ = rmls::commit::validate_key_package::<FastMockCryptoProvider>(
                fix.suite,
                &kp,
                &fix.bob_group.group_context().extensions,
                Some(100),
            );
            let kp_msg = MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::KeyPackage(Box::new(kp)),
            };
            if let Ok(wire) = kp_msg.to_bytes() {
                let _ = MlsMessage::from_bytes(&maybe_corrupt_wire(wire, &mut cur));
            }
        }
        _ => {
            // Mutated RatchetTree validation + Snapshot v2 TLV mutation (with valid domain-separated HMAC!)
            if let Some(tb) = mutate_tree_to_wire(&fix.tree, &mut cur)
                && let Ok(tree) = RatchetTree::decode_wire(&tb)
            {
                let _ =
                    tree.validate::<FastMockCryptoProvider>(fix.suite, fix.bob_group.group_id());
                let _ = tree.validate_structure_for_suite(fix.suite);
            }

            // Mutate a real Snapshot v2 payload and re-MAC so we penetrate into TLV decoding
            let snap_full = &fix.bob_pre_snapshot;
            if snap_full.len() > 40 {
                let mut payload = snap_full[..snap_full.len() - 32].to_vec();
                let n_flips = 1 + usize::from(cur.next_u8() % 4);
                for _ in 0..n_flips {
                    let off = 6 + (usize::from(cur.next_u16()) % (payload.len() - 6));
                    payload[off] ^= cur.next_u8() | 1;
                }
                if (flags & 0x20) != 0 {
                    // Append an unknown critical (0x80FF) or optional (0x00FF) TLV
                    let tag: u16 = if (cur.next_u8() & 1) == 0 {
                        0x80FF
                    } else {
                        0x00FF
                    };
                    payload.extend_from_slice(&tag.to_be_bytes());
                    payload.extend_from_slice(&4u32.to_be_bytes());
                    payload.extend_from_slice(&[1, 2, 3, 4]);
                }
                if let Ok(mac) = FastMockCryptoProvider::hmac_sha256_chunks(
                    &SNAP_MAC_KEY,
                    &[&payload, &0u64.to_be_bytes()],
                ) {
                    let mut signed = Vec::with_capacity(payload.len() + 32);
                    signed.extend_from_slice(&payload);
                    signed.extend_from_slice(&mac);
                    if let Ok(restored) = Group::<FastMockCryptoProvider>::restore_verified(
                        &signed,
                        &SNAP_MAC_KEY,
                        None,
                        0,
                        0,
                    ) {
                        let _ = restored.snapshot(&SNAP_MAC_KEY);
                    }
                }
            }

            // Exercise AppDataDictionary decoding with mutated bytes
            let _ = decode_dictionary(&cur.next_bytes(24), ExtensionSite::GroupContext);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rmls::crypto::RustCryptoProvider;

    #[test]
    fn structured_wire_exercises_all_suites_and_artifacts_without_panic() {
        for suite_idx in 0u8..4 {
            for kind in 0u8..8 {
                for flags in [0x00u8, 0x3Fu8] {
                    let mut input = vec![suite_idx, kind, flags, 0x05];
                    for i in 0u8..24 {
                        input.push(i.wrapping_mul(29).wrapping_add(suite_idx * 7 + kind * 3));
                    }
                    run_structured_wire_fuzz::<RustCryptoProvider>(&input);
                }
            }
        }
    }
}
