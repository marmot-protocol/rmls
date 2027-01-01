//! Negative (accept/reject) differential testing across `rmls-rc`, `rmls-libcrux`,
//! `OpenMLS`, and `mls-rs` (on classical suites `0x0001`, `0x0003`; 3-way on PQ suites
//! `0x0010`, `0x0020`).
//!
//! Generates live MLS wire artifacts from real active groups, applies targeted RFC 9420
//! wire-level and cryptographically-authentic semantic mutations (valid signatures, valid
//! membership MACs, valid AEAD encryption), feeds each mutated artifact to fresh/isolated
//! instances of every implementation, and asserts accept/reject parity.

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Decode, Encode, Writer};
use rmls::commit::make_welcome;
use rmls::crypto::{CryptoProvider, LibcruxPqProvider, RustCryptoProvider, sign_with_label};
use rmls::framing::{
    FramedContent, FramedContentBody, MlsMessage, MlsMessageBody, PrivateMessage, PublicMessage,
    SenderData, protect_public_message, sign_framed_content,
};
use rmls::hpke;
use rmls::key_schedule::{EpochSecrets, compute_membership_tag};
use rmls::proposals::{Commit, Proposal, ProposalOrRef, ReInitProposal};
use rmls::secret_tree::apply_reuse_guard;
use rmls::snapshot::{SnapshotData, decode_snapshot};
use rmls::tree::RatchetTree;
use rmls::types::{
    Capabilities, CipherSuite, ContentType, Credential, Extension, GroupContext, GroupInfo,
    KeyPackage, LeafNode, LeafNodeSource, Lifetime, Node, ProtocolVersion, Sender, WireFormat,
};

use crate::mlsrs_peer;
use crate::openmls_peer::OpenMlsPeer;
use crate::peer::{ImplKind, InteropPeer};
use crate::rmls_peer::{RmlsPeer, now_secs};

struct NegRng(u64);
impl TryRng for NegRng {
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
impl TryCryptoRng for NegRng {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TargetOp {
    ProcessMessage,
    ExternalJoin,
    CommitAdd,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ParityPolicy {
    /// Every implementation MUST reject.
    AllReject,
    /// `rmls` MUST reject; another reference stack is known to accept (documented with reason).
    RmlsStricter {
        openmls_may_accept: bool,
        mlsrs_may_accept: bool,
        reason: &'static str,
    },
}

struct NegOutcome {
    name: &'static str,
    suite: u16,
    results: Vec<(ImplKind, Result<(), String>)>,
}

fn spawn_peer(kind: ImplKind, suite: u16, id: &[u8], seed: u64) -> Box<dyn InteropPeer> {
    match kind {
        ImplKind::RmlsRustCrypto => {
            Box::new(RmlsPeer::<RustCryptoProvider>::new(kind, suite, id, seed))
        }
        ImplKind::RmlsLibcruxPq => {
            Box::new(RmlsPeer::<LibcruxPqProvider>::new(kind, suite, id, seed))
        }
        ImplKind::OpenMls => Box::new(OpenMlsPeer::new(suite, id)),
        ImplKind::MlsRs => mlsrs_peer::new_mlsrs_peer(suite, id),
        ImplKind::Zmls => panic!("zmls not part of default negative differential matrix"),
    }
}

fn target_kinds(suite: u16) -> Vec<ImplKind> {
    if suite == 0x0001 || suite == 0x0003 {
        vec![
            ImplKind::RmlsRustCrypto,
            ImplKind::RmlsLibcruxPq,
            ImplKind::OpenMls,
            ImplKind::MlsRs,
        ]
    } else {
        vec![
            ImplKind::RmlsRustCrypto,
            ImplKind::RmlsLibcruxPq,
            ImplKind::OpenMls,
        ]
    }
}

/// Live 4-member (classical) or 3-member (PQ) group led by an `rmls-rc` committer (`leaf 0`)
/// plus one target peer per tested implementation (`rmls-rc`, `rmls-libcrux`, `openmls`, `mls-rs`).
struct LiveFixture {
    suite: u16,
    cs: CipherSuite,
    committer: RmlsPeer<RustCryptoProvider>,
    targets: Vec<Box<dyn InteropPeer>>,
    stale_commit_wire: Vec<u8>,
    valid_commit_wire: Vec<u8>,
    valid_app_wire: Vec<u8>,
    valid_group_info_wire: Vec<u8>,
    valid_kp_wire: Vec<u8>,
    snap: SnapshotData,
}

impl LiveFixture {
    /// Build a deterministic live group where `committer` (leaf 0) has added all target peers
    /// and performed one Update commit so the tree has populated non-blank parent nodes with valid
    /// parent hashes, AND another member has been added after an update so `unmerged_leaves` exist.
    fn build(suite: u16, seed_salt: u64) -> Self {
        let cs = CipherSuite::from_u16(suite).expect("suite");
        let kinds = target_kinds(suite);
        let mut committer = RmlsPeer::<RustCryptoProvider>::new(
            ImplKind::RmlsRustCrypto,
            suite,
            b"neg-committer",
            10_000 + seed_salt,
        );
        committer.create_group(&format!("neg-{suite:04x}-{seed_salt}").into_bytes());

        let mut targets: Vec<Box<dyn InteropPeer>> = Vec::with_capacity(kinds.len());
        let mut stale_commit_wire = Vec::new();

        for (i, &k) in kinds.iter().enumerate() {
            let mut peer = spawn_peer(
                k,
                suite,
                format!("neg-peer-{i}").as_bytes(),
                20_000 + seed_salt * 100 + i as u64,
            );
            let kp = peer.create_key_package();
            let cb = committer.commit_add(&kp, false);
            for t in &mut targets {
                t.process_commit(&cb.commit_wire, false);
            }
            peer.join_welcome(cb.welcome_wire.as_ref().expect("welcome"));
            targets.push(peer);

            // After adding peer 1, have committer do an Update so parent node 1 has a valid
            // non-empty parent_hash; subsequent adds create unmerged_leaves in parent nodes!
            if i == 1 {
                let upd = committer.commit_update(false);
                stale_commit_wire = upd.commit_wire.clone();
                for t in &mut targets {
                    t.process_commit(&upd.commit_wire, false);
                }
            }
        }

        // Export GroupInfo & SnapshotData BEFORE generating post-snapshot test messages
        let valid_group_info_wire = committer.export_group_info();
        let mac_key = [0x42u8; 32];
        let snap_bytes = committer
            .group
            .as_ref()
            .unwrap()
            .snapshot(&mac_key)
            .expect("snapshot");
        let snap = decode_snapshot::<RustCryptoProvider>(
            snap_bytes.as_slice(),
            &mac_key,
            None,
            0,
        )
        .expect("decode snapshot");

        // Prepare valid baseline messages without mutating committer's epoch (use cloned Group!)
        let mut cloned_group = committer.group.as_ref().unwrap().clone();
        let mut rng = NegRng(0xCAFE ^ seed_salt);
        let st_commit = cloned_group
            .create_commit(vec![], false, vec![], false, None, &|_| None, &mut rng)
            .expect("baseline commit");
        let valid_commit_wire = st_commit.commit_message.expect("commit wire");
        let valid_app_wire = cloned_group
            .create_application_message(b"baseline-app-payload", vec![], &mut rng)
            .expect("baseline app");

        // Valid baseline KeyPackage from a fresh outsider
        let mut outsider = RmlsPeer::<RustCryptoProvider>::new(
            ImplKind::RmlsRustCrypto,
            suite,
            b"neg-outsider",
            30_000 + seed_salt,
        );
        let valid_kp_wire = outsider.create_key_package();

        Self {
            suite,
            cs,
            committer,
            targets,
            stale_commit_wire,
            valid_commit_wire,
            valid_app_wire,
            valid_group_info_wire,
            valid_kp_wire,
            snap,
        }
    }

    fn sign_and_mac_public_msg(
        &self,
        content: FramedContent,
        confirmation_tag: Option<Vec<u8>>,
        rng: &mut NegRng,
    ) -> Vec<u8> {
        let auth = sign_framed_content::<RustCryptoProvider>(
            self.cs,
            WireFormat::PublicMessage,
            content,
            Some(&self.snap.group_context),
            confirmation_tag,
            &self.committer.sig_seed,
            rng,
        )
        .expect("sign framed");
        let pm = protect_public_message::<RustCryptoProvider>(
            self.cs,
            auth,
            &self.snap.group_context,
            Some(self.snap.epoch_secrets.membership_key.as_slice()),
        )
        .expect("protect public");
        MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(Box::new(pm)),
        }
        .to_bytes()
        .expect("encode msg")
    }

    /// Sign and compute a valid membership_tag even for `ContentType::Application`
    /// (bypassing `protect_public_message`'s own guard so we test receiver rejection!).
    fn sign_and_mac_public_raw(
        &self,
        content: FramedContent,
        confirmation_tag: Option<Vec<u8>>,
        rng: &mut NegRng,
    ) -> Vec<u8> {
        let ct = content.content_type();
        let auth = sign_framed_content::<RustCryptoProvider>(
            self.cs,
            WireFormat::PublicMessage,
            content,
            Some(&self.snap.group_context),
            confirmation_tag,
            &self.committer.sig_seed,
            rng,
        )
        .expect("sign raw");
        let tbs = auth
            .content
            .encode_tbs(WireFormat::PublicMessage, Some(&self.snap.group_context))
            .expect("tbs");
        let mut auth_w = Writer::new();
        auth.auth.encode_for(ct, &mut auth_w).expect("encode auth");
        let mtag = compute_membership_tag::<RustCryptoProvider>(
            self.cs,
            self.snap.epoch_secrets.membership_key.as_slice(),
            &tbs,
            auth_w.as_slice(),
        )
        .expect("mtag");
        let pm = PublicMessage {
            content: auth.content,
            auth: auth.auth,
            membership_tag: Some(mtag),
        };
        MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(Box::new(pm)),
        }
        .to_bytes()
        .expect("encode raw public")
    }

    fn recompute_membership_tag(&self, pm: &mut PublicMessage) {
        let ct = pm.content.content_type();
        let tbs = pm
            .content
            .encode_tbs(WireFormat::PublicMessage, Some(&self.snap.group_context))
            .expect("tbs");
        let mut auth_w = Writer::new();
        pm.auth.encode_for(ct, &mut auth_w).expect("encode auth");
        pm.membership_tag = Some(
            compute_membership_tag::<RustCryptoProvider>(
                self.cs,
                self.snap.epoch_secrets.membership_key.as_slice(),
                &tbs,
                auth_w.as_slice(),
            )
            .expect("mtag"),
        );
    }

    fn eval_on_targets(
        mut self,
        name: &'static str,
        op: TargetOp,
        wire: &[u8],
    ) -> NegOutcome {
        let mut results = Vec::with_capacity(self.targets.len());
        match op {
            TargetOp::ExternalJoin => {
                // ExternalJoin MUST run on fresh outsider peers whose signature keys are NOT
                // already present in the group's RatchetTree (otherwise RFC 9420 §7.3 key
                // uniqueness rejects even a valid GroupInfo!).
                for (i, &k) in target_kinds(self.suite).iter().enumerate() {
                    let mut outsider = spawn_peer(
                        k,
                        self.suite,
                        format!("neg-ext-outsider-{i}").as_bytes(),
                        90_000 + i as u64,
                    );
                    results.push((outsider.kind(), outsider.try_external_join(wire)));
                }
            }
            TargetOp::ProcessMessage => {
                for t in &mut self.targets {
                    results.push((t.kind(), t.try_process_message(wire)));
                }
            }
            TargetOp::CommitAdd => {
                for t in &mut self.targets {
                    results.push((t.kind(), t.try_commit_add(wire)));
                }
            }
        }
        NegOutcome {
            name,
            suite: self.suite,
            results,
        }
    }
}

fn verify_outcome(outcome: &NegOutcome, policy: ParityPolicy) {
    let mut rmls_rc_ok = None;
    let mut rmls_lc_ok = None;
    let mut openmls_ok = None;
    let mut mlsrs_ok = None;

    for (kind, res) in &outcome.results {
        match kind {
            ImplKind::RmlsRustCrypto => rmls_rc_ok = Some(res.is_ok()),
            ImplKind::RmlsLibcruxPq => rmls_lc_ok = Some(res.is_ok()),
            ImplKind::OpenMls => openmls_ok = Some(res.is_ok()),
            ImplKind::MlsRs => mlsrs_ok = Some(res.is_ok()),
            ImplKind::Zmls => {}
        }
    }

    // Invariant 1: rmls-rc and rmls-libcrux MUST have 100% identical accept/reject behavior!
    assert_eq!(
        rmls_rc_ok, rmls_lc_ok,
        "BACKEND PARITY FAILURE in {} (suite {:#06x}): rmls-rc={:?}, rmls-libcrux={:?}",
        outcome.name, outcome.suite, outcome.results[0], outcome.results[1]
    );

    let rmls_accepted = rmls_rc_ok.unwrap_or(false);
    // Invariant 2: rmls MUST reject EVERY negative test case!
    assert!(
        !rmls_accepted,
        "RMLS ACCEPTED NEGATIVE CASE '{}' (suite {:#06x})! results={:?}",
        outcome.name, outcome.suite, outcome.results
    );

    match policy {
        ParityPolicy::AllReject => {
            for (kind, res) in &outcome.results {
                assert!(
                    res.is_err(),
                    "DIFFERENTIAL DIVERGENCE in '{}' (suite {:#06x}): {} ACCEPTED while rmls REJECTED! results={:?}",
                    outcome.name,
                    outcome.suite,
                    kind.name(),
                    outcome.results
                );
            }
        }
        ParityPolicy::RmlsStricter {
            openmls_may_accept,
            mlsrs_may_accept,
            reason,
        } => {
            if let Some(true) = openmls_ok {
                assert!(
                    openmls_may_accept,
                    "UNEXPECTED OpenMLS ACCEPT in '{}' (suite {:#06x}): results={:?}",
                    outcome.name, outcome.suite, outcome.results
                );
            }
            if let Some(true) = mlsrs_ok {
                assert!(
                    mlsrs_may_accept,
                    "UNEXPECTED mls-rs ACCEPT in '{}' (suite {:#06x}): results={:?}",
                    outcome.name, outcome.suite, outcome.results
                );
            }
            let _ = reason;
        }
    }
}

fn encode_tree_nodes(nodes: &[Option<Node>]) -> Vec<u8> {
    let mut end = nodes.len();
    while end > 0 && nodes[end - 1].is_none() {
        end -= 1;
    }
    let mut w = Writer::new();
    w.write_sub(|sub| {
        for maybe in &nodes[..end] {
            sub.write_option(maybe, |n, w2| n.encode(w2))?;
        }
        Ok(())
    })
    .expect("encode tree");
    w.into_bytes()
}

fn mutate_tree_in_group_info(
    cs: CipherSuite,
    gi_wire: &[u8],
    sig_seed: &[u8; 32],
    recompute_tree_hash: bool,
    mutator: impl FnOnce(&mut Vec<Option<Node>>),
) -> Vec<u8> {
    let MlsMessage {
        body: MlsMessageBody::GroupInfo(mut gi),
        ..
    } = MlsMessage::from_bytes(gi_wire).expect("decode gi")
    else {
        panic!("expected GroupInfo");
    };
    let rt_ext = gi
        .extensions
        .iter_mut()
        .find(|e| e.extension_type == Extension::RATCHET_TREE)
        .expect("ratchet_tree ext");
    let tree = RatchetTree::decode_wire(&rt_ext.extension_data).expect("decode tree");
    let mut nodes: Vec<Option<Node>> = tree
        .nodes()
        .iter()
        .map(|o| o.as_ref().map(|a| (**a).clone()))
        .collect();
    mutator(&mut nodes);
    let mutated_wire = encode_tree_nodes(&nodes);
    rt_ext.extension_data = mutated_wire.clone();

    if recompute_tree_hash {
        let mut mutated_tree = RatchetTree::decode_wire(&mutated_wire).expect("re-decode tree");
        gi.group_context.tree_hash = mutated_tree
            .compute_and_cache_tree_hash::<RustCryptoProvider>(cs)
            .expect("tree hash");
    }

    let mut rng = NegRng(0x5160);
    let tbs = gi.encode_tbs().expect("gi tbs");
    gi.signature = sign_with_label::<RustCryptoProvider>(cs, sig_seed, b"GroupInfoTBS", &tbs, &mut rng)
        .expect("sign gi");

    MlsMessage {
        version: ProtocolVersion::Mls10,
        body: MlsMessageBody::GroupInfo(gi),
    }
    .to_bytes()
    .expect("encode gi")
}

/// Replace the first 1-byte TLS varint at `offset` (whose value < 64) with a non-minimal
/// 2-byte encoding (`0x40, len`) per RFC 9420 §2.1.2.
fn make_non_minimal_varint_at(bytes: &[u8], offset: usize) -> Vec<u8> {
    let len = bytes[offset];
    assert!(len < 64, "expected 1-byte varint at offset {offset}, got {len:#x}");
    let mut out = Vec::with_capacity(bytes.len() + 1);
    out.extend_from_slice(&bytes[..offset]);
    out.push(0x40);
    out.push(len);
    out.extend_from_slice(&bytes[offset + 1..]);
    out
}

/// Build a validly-signed, validly-AEAD-encrypted `PrivateMessage` (Application) with
/// nonzero padding bytes after `FramedContentAuthData` (RFC 9420 §6.3.1).
fn build_nonzero_padding_private_app(fix: &LiveFixture) -> Vec<u8> {
    let mut rng = NegRng(0xBAD0_9AD0 ^ u64::from(fix.suite));
    let content = FramedContent {
        group_id: fix.snap.group_context.group_id.clone(),
        epoch: fix.snap.group_context.epoch,
        sender: Sender::Member(fix.snap.own_leaf),
        authenticated_data: Vec::new(),
        body: FramedContentBody::Application(b"hello-nonzero-pad".to_vec()),
    };
    let auth = sign_framed_content::<RustCryptoProvider>(
        fix.cs,
        WireFormat::PrivateMessage,
        content,
        Some(&fix.snap.group_context),
        None,
        &fix.committer.sig_seed,
        &mut rng,
    )
    .expect("sign app");

    let (generation, gk, _plan) = fix
        .snap
        .secret_tree
        .peek_send_key::<RustCryptoProvider>(fix.snap.own_leaf, ContentType::Application)
        .expect("peek send key");
    let mut reuse_guard = [0u8; 4];
    rng.fill_bytes(&mut reuse_guard);
    let nonce = apply_reuse_guard(gk.nonce.as_array(), &reuse_guard);

    let mut pt = Writer::new();
    auth.content.body.encode_body(&mut pt).expect("body");
    auth.auth
        .encode_for(ContentType::Application, &mut pt)
        .expect("auth");
    // Append nonzero padding (RFC 9420 §6.3.1 requires ALL padding bytes to be 0x00!)
    pt.write_bytes(&[0x00, 0x00, 0x01, 0x00]);

    let mut content_aad = Writer::new();
    content_aad
        .write_opaque(&fix.snap.group_context.group_id)
        .unwrap();
    content_aad.write_u64(fix.snap.group_context.epoch);
    ContentType::Application.encode(&mut content_aad).unwrap();
    content_aad.write_opaque(&[]).unwrap();

    let ciphertext = RustCryptoProvider::aead_seal(
        fix.cs,
        gk.key.as_slice(),
        nonce.as_slice(),
        content_aad.as_slice(),
        pt.as_slice(),
    )
    .expect("seal content");

    let sample_len = fix.cs.hash_len().min(ciphertext.len());
    let sample = &ciphertext[..sample_len];
    let sd_key = rmls::crypto::expand_with_label::<RustCryptoProvider>(
        fix.cs,
        fix.snap.epoch_secrets.sender_data_secret.as_slice(),
        b"key",
        sample,
        fix.cs.aead_key_len(),
    )
    .expect("sd key");
    let sd_nonce = rmls::crypto::expand_with_label::<RustCryptoProvider>(
        fix.cs,
        fix.snap.epoch_secrets.sender_data_secret.as_slice(),
        b"nonce",
        sample,
        12,
    )
    .expect("sd nonce");

    let mut sd_aad = Writer::new();
    sd_aad
        .write_opaque(&fix.snap.group_context.group_id)
        .unwrap();
    sd_aad.write_u64(fix.snap.group_context.epoch);
    ContentType::Application.encode(&mut sd_aad).unwrap();

    let sd = SenderData {
        leaf_index: fix.snap.own_leaf,
        generation,
        reuse_guard,
    };
    let sd_bytes = sd.to_bytes().unwrap();
    let encrypted_sender_data = RustCryptoProvider::aead_seal(
        fix.cs,
        sd_key.as_slice(),
        sd_nonce.as_slice(),
        sd_aad.as_slice(),
        &sd_bytes,
    )
    .expect("seal sd");

    let pm = PrivateMessage {
        group_id: fix.snap.group_context.group_id.clone(),
        epoch: fix.snap.group_context.epoch,
        content_type: ContentType::Application,
        authenticated_data: Vec::new(),
        encrypted_sender_data,
        ciphertext,
    };
    MlsMessage {
        version: ProtocolVersion::Mls10,
        body: MlsMessageBody::PrivateMessage(Box::new(pm)),
    }
    .to_bytes()
    .expect("encode priv")
}

/// Build a custom validly-signed KeyPackage with arbitrary field mutation before signing.
fn build_mutated_key_package(
    cs: CipherSuite,
    seed: u64,
    mutator: impl FnOnce(&mut KeyPackage),
) -> Vec<u8> {
    let mut rng = NegRng(seed);
    let mut sig_seed = [0u8; 32];
    rng.fill_bytes(&mut sig_seed);
    let mut init_ikm = [0u8; 32];
    let mut leaf_ikm = [0u8; 32];
    rng.fill_bytes(&mut init_ikm);
    rng.fill_bytes(&mut leaf_ikm);
    let (_, init_pk) = hpke::derive_key_pair::<RustCryptoProvider>(cs, &init_ikm).unwrap();
    let (_, leaf_pk) = hpke::derive_key_pair::<RustCryptoProvider>(cs, &leaf_ikm).unwrap();
    let sig_pk = RustCryptoProvider::sig_public_key(cs, &sig_seed);
    let now = now_secs();
    let leaf = LeafNode {
        encryption_key: leaf_pk,
        signature_key: sig_pk,
        credential: Credential::Basic(b"mut-kp".to_vec()),
        capabilities: Capabilities {
            versions: vec![ProtocolVersion::Mls10 as u16],
            cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
            extensions: vec![Extension::APP_DATA_DICTIONARY, Extension::LAST_RESORT_LEGACY, 0xff01],
            proposals: vec![8, 9, 10],
            credentials: vec![Credential::BASIC_TYPE],
        },
        leaf_node_source: LeafNodeSource::KeyPackage(Lifetime {
            not_before: now.saturating_sub(3600),
            not_after: now + 604_800,
        }),
        extensions: vec![],
        signature: vec![],
    };
    let mut kp = KeyPackage {
        version: ProtocolVersion::Mls10,
        cipher_suite: cs,
        init_key: init_pk,
        leaf_node: leaf,
        extensions: vec![],
        signature: vec![],
    };
    mutator(&mut kp);
    let leaf_tbs = match kp.leaf_node.leaf_node_source {
        LeafNodeSource::KeyPackage(_) => kp.leaf_node.encode_tbs(None, None).unwrap(),
        LeafNodeSource::Update | LeafNodeSource::Commit(_) => kp
            .leaf_node
            .encode_tbs(Some(b"dummy-group"), Some(0))
            .unwrap(),
    };
    kp.leaf_node.signature =
        sign_with_label::<RustCryptoProvider>(cs, &sig_seed, b"LeafNodeTBS", &leaf_tbs, &mut rng)
            .unwrap();
    let kp_tbs = kp.encode_tbs().unwrap();
    kp.signature =
        sign_with_label::<RustCryptoProvider>(cs, &sig_seed, b"KeyPackageTBS", &kp_tbs, &mut rng)
            .unwrap();
    MlsMessage {
        version: ProtocolVersion::Mls10,
        body: MlsMessageBody::KeyPackage(Box::new(kp)),
    }
    .to_bytes()
    .unwrap()
}

/// Build a fresh group + newly-generated invitees (one per implementation) and a valid Welcome
/// whose encrypted GroupInfo can be mutated and re-encrypted cleanly for every invitee!
fn test_welcome_mutation(
    suite: u16,
    name: &'static str,
    seed_salt: u64,
    policy: ParityPolicy,
    mutate_welcome_wire: impl FnOnce(CipherSuite, &[u8; 32], &GroupContext, &RatchetTree, &[(u32, KeyPackage)], Vec<u8>) -> Vec<u8>,
) {
    let cs = CipherSuite::from_u16(suite).expect("suite");
    let kinds = target_kinds(suite);
    let mut creator = RmlsPeer::<RustCryptoProvider>::new(
        ImplKind::RmlsRustCrypto,
        suite,
        b"wel-creator",
        40_000 + seed_salt,
    );
    creator.create_group(&format!("wel-{suite:04x}-{seed_salt}").into_bytes());

    // Add one existing member & do an Update so the tree has populated parent hashes!
    let mut helper = RmlsPeer::<RustCryptoProvider>::new(
        ImplKind::RmlsRustCrypto,
        suite,
        b"wel-helper",
        41_000 + seed_salt,
    );
    let helper_kp = helper.create_key_package();
    let cb0 = creator.commit_add(&helper_kp, false);
    helper.join_welcome(cb0.welcome_wire.as_ref().unwrap());
    let cb_upd = creator.commit_update(false);
    helper.process_commit(&cb_upd.commit_wire, false);

    // Prepare fresh invitees (one per tested implementation)
    let mut invitees: Vec<Box<dyn InteropPeer>> = Vec::with_capacity(kinds.len());
    let mut add_props: Vec<Proposal> = Vec::with_capacity(kinds.len());
    let mut kps_for_welcome: Vec<(u32, KeyPackage)> = Vec::with_capacity(kinds.len());
    for (i, &k) in kinds.iter().enumerate() {
        let mut peer = spawn_peer(
            k,
            suite,
            format!("wel-joiner-{i}").as_bytes(),
            42_000 + seed_salt * 100 + i as u64,
        );
        let kp_wire = peer.create_key_package();
        let MlsMessage {
            body: MlsMessageBody::KeyPackage(kp),
            ..
        } = MlsMessage::from_bytes(&kp_wire).unwrap()
        else {
            panic!("kp");
        };
        add_props.push(Proposal::Add(kp.clone()));
        kps_for_welcome.push((2 + i as u32, *kp));
        invitees.push(peer);
    }

    let mut rng = NegRng(43_000 + seed_salt);
    let g = creator.group.as_mut().unwrap();
    let st = g
        .create_commit(add_props, false, vec![], false, None, &|_| None, &mut rng)
        .expect("welcome batch commit");
    let valid_welcome = st.welcome.clone().expect("welcome");
    g.merge_staged_commit(st).unwrap();

    let mutated = mutate_welcome_wire(
        cs,
        &creator.sig_seed,
        g.group_context(),
        g.tree(),
        &kps_for_welcome,
        valid_welcome,
    );

    let mut results = Vec::with_capacity(invitees.len());
    for inv in &mut invitees {
        results.push((inv.kind(), inv.try_join_welcome(&mutated)));
    }
    verify_outcome(
        &NegOutcome {
            name,
            suite,
            results,
        },
        policy,
    );
}

/// Re-encrypt a mutated `GroupInfo` into a cryptographically valid `Welcome` for all invitees
/// (using a freshly derived valid `EpochSecrets` + real HPKE encryption + valid `GroupInfo` sig!).
fn build_reencrypted_welcome(
    cs: CipherSuite,
    sig_seed: &[u8; 32],
    gc: &GroupContext,
    tree: &RatchetTree,
    added_members: &[(u32, KeyPackage)],
    mutate_gi: impl FnOnce(&mut GroupInfo),
) -> Vec<u8> {
    let mut rng = NegRng(0x5EED_CAFE);
    let mut init_secret = vec![0u8; cs.hash_len()];
    let mut commit_secret = vec![0u8; cs.hash_len()];
    let zero_psk = vec![0u8; cs.hash_len()];
    rng.fill_bytes(&mut init_secret);
    rng.fill_bytes(&mut commit_secret);

    let mut gi = GroupInfo {
        group_context: gc.clone(),
        extensions: vec![Extension {
            extension_type: Extension::RATCHET_TREE,
            extension_data: tree.encode_wire().unwrap(),
        }],
        confirmation_tag: vec![0u8; cs.hash_len()],
        signer: 0,
        signature: Vec::new(),
    };
    mutate_gi(&mut gi);

    let gc_bytes = gi.group_context.to_bytes().unwrap();
    let epoch_secrets = EpochSecrets::derive::<RustCryptoProvider>(
        cs,
        &init_secret,
        &commit_secret,
        &zero_psk,
        &gc_bytes,
    )
    .unwrap();
    gi.confirmation_tag = rmls::key_schedule::compute_confirmation_tag::<RustCryptoProvider>(
        cs,
        epoch_secrets.confirmation_key.as_slice(),
        &gi.group_context.confirmed_transcript_hash,
    )
    .unwrap();
    let tbs = gi.encode_tbs().unwrap();
    gi.signature = sign_with_label::<RustCryptoProvider>(cs, sig_seed, b"GroupInfoTBS", &tbs, &mut rng)
        .unwrap();

    // Note: no path_secret needed because we only test GroupInfo validation after decrypt!
    let welcome = make_welcome::<RustCryptoProvider>(
        cs,
        &gi,
        &epoch_secrets,
        added_members,
        0,
        &[],
        &[],
        &mut rng,
    )
    .unwrap();
    MlsMessage {
        version: ProtocolVersion::Mls10,
        body: MlsMessageBody::Welcome(Box::new(welcome)),
    }
    .to_bytes()
    .unwrap()
}

pub fn run_negative_differential_suite(suite: u16) -> usize {
    let cs = CipherSuite::from_u16(suite).expect("valid suite");
    let other_suite = match suite {
        0x0001 => CipherSuite::from_u16(0x0003).unwrap(),
        0x0003 => CipherSuite::from_u16(0x0001).unwrap(),
        0x0010 => CipherSuite::from_u16(0x0020).unwrap(),
        0x0020 => CipherSuite::from_u16(0x0010).unwrap(),
        _ => panic!("unexpected suite {suite:#06x}"),
    };
    let mut count = 0usize;
    let mut salt = 1u64;
    let mut next_salt = || {
        salt += 1;
        salt
    };

    // =========================================================================
    // 0. Positive Controls: prove unmutated baseline artifacts are ACCEPTED by
    //    every implementation before testing mutated variants!
    // =========================================================================
    {
        let mut fix = LiveFixture::build(suite, next_salt());
        for t in &mut fix.targets {
            assert!(
                t.try_process_message(&fix.valid_app_wire).is_ok(),
                "positive control valid_app_wire failed on {} (suite {suite:#06x})",
                t.kind().name()
            );
            assert!(
                t.try_process_message(&fix.valid_commit_wire).is_ok(),
                "positive control valid_commit_wire failed on {} (suite {suite:#06x})",
                t.kind().name()
            );
        }
        let fix_gi = LiveFixture::build(suite, next_salt());
        for (i, &k) in target_kinds(suite).iter().enumerate() {
            let mut outsider = spawn_peer(
                k,
                suite,
                format!("pos-ext-outsider-{i}").as_bytes(),
                91_000 + i as u64,
            );
            assert!(
                outsider.try_external_join(&fix_gi.valid_group_info_wire).is_ok(),
                "positive control valid_group_info_wire failed on {} (suite {suite:#06x})",
                outsider.kind().name()
            );
        }
        let mut fix_kp = LiveFixture::build(suite, next_salt());
        for t in &mut fix_kp.targets {
            assert!(
                t.try_commit_add(&fix_kp.valid_kp_wire).is_ok(),
                "positive control valid_kp_wire failed on {} (suite {suite:#06x})",
                t.kind().name()
            );
        }
        // Positive control for Welcome: unmutated Welcome MUST be accepted by all invitees!
        {
            let kinds = target_kinds(suite);
            let mut creator = RmlsPeer::<RustCryptoProvider>::new(
                ImplKind::RmlsRustCrypto,
                suite,
                b"pos-wel-creator",
                92_000,
            );
            creator.create_group(&format!("pos-wel-{suite:04x}").into_bytes());
            let mut invitees: Vec<Box<dyn InteropPeer>> = Vec::with_capacity(kinds.len());
            let mut add_props: Vec<Proposal> = Vec::with_capacity(kinds.len());
            for (i, &k) in kinds.iter().enumerate() {
                let mut peer = spawn_peer(
                    k,
                    suite,
                    format!("pos-wel-joiner-{i}").as_bytes(),
                    93_000 + i as u64,
                );
                let kp_wire = peer.create_key_package();
                let MlsMessage {
                    body: MlsMessageBody::KeyPackage(kp),
                    ..
                } = MlsMessage::from_bytes(&kp_wire).unwrap()
                else {
                    panic!("kp");
                };
                add_props.push(Proposal::Add(kp));
                invitees.push(peer);
            }
            let mut rng = NegRng(94_000);
            let st = creator
                .group
                .as_mut()
                .unwrap()
                .create_commit(add_props, false, vec![], false, None, &|_| None, &mut rng)
                .unwrap();
            let valid_welcome = st.welcome.clone().unwrap();
            for inv in &mut invitees {
                assert!(
                    inv.try_join_welcome(&valid_welcome).is_ok(),
                    "positive control valid_welcome failed on {} (suite {suite:#06x})",
                    inv.kind().name()
                );
            }
        }
    }

    // =========================================================================
    // A. Wire Framing & Codec Mutations (11 cases)
    // =========================================================================

    // 1. Trailing garbage on PublicMessage Commit
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut wire = fix.valid_commit_wire.clone();
        wire.push(0x00);
        verify_outcome(
            &fix.eval_on_targets("wire_trailing_garbage_commit", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 2. Trailing garbage on PrivateMessage Application
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut wire = fix.valid_app_wire.clone();
        wire.push(0xFF);
        verify_outcome(
            &fix.eval_on_targets("wire_trailing_garbage_app", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 3. Trailing garbage on KeyPackage
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut wire = fix.valid_kp_wire.clone();
        wire.push(0x42);
        verify_outcome(
            &fix.eval_on_targets("wire_trailing_garbage_kp", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 4. Trailing garbage on GroupInfo
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut wire = fix.valid_group_info_wire.clone();
        wire.push(0x55);
        verify_outcome(
            &fix.eval_on_targets("wire_trailing_garbage_group_info", TargetOp::ExternalJoin, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 5. Trailing garbage on Welcome
    test_welcome_mutation(
        suite,
        "wire_trailing_garbage_welcome",
        next_salt(),
        ParityPolicy::AllReject,
        |_, _, _, _, _, mut w| {
            w.push(0xAA);
            w
        },
    );
    count += 1;

    // 6. Non-minimal TLS varint on PublicMessage Commit group_id (offset 4: version[2] + wf[2])
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = make_non_minimal_varint_at(&fix.valid_commit_wire, 4);
        verify_outcome(
            &fix.eval_on_targets("wire_non_minimal_varint_commit", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 7. Non-minimal TLS varint on KeyPackage init_key (offset 8: version[2]+wf[2]+kp.ver[2]+kp.cs[2])
    // Note: for PQ suites init_key is > 63 bytes (1216 bytes), so mutate a short opaque field instead
    // (for classical suites init_key is 32 bytes; for PQ suites use 4-byte non-minimal varint on init_key!).
    {
        let fix = LiveFixture::build(suite, next_salt());
        let raw = &fix.valid_kp_wire;
        let wire = if raw[8] < 64 {
            make_non_minimal_varint_at(raw, 8)
        } else {
            // 2-byte varint `0x40..` -> promote to non-minimal 4-byte varint `0x80 0x00 hi lo`
            let len = (((raw[8] & 0x3f) as u32) << 8) | (raw[9] as u32);
            let mut out = Vec::with_capacity(raw.len() + 2);
            out.extend_from_slice(&raw[..8]);
            out.extend_from_slice(&(0x8000_0000u32 | len).to_be_bytes());
            out.extend_from_slice(&raw[10..]);
            out
        };
        verify_outcome(
            &fix.eval_on_targets("wire_non_minimal_varint_kp", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 8. Truncated PublicMessage Commit
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut wire = fix.valid_commit_wire.clone();
        wire.truncate(wire.len().saturating_sub(4));
        verify_outcome(
            &fix.eval_on_targets("wire_truncated_commit", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 9. Wrong protocol_version (0x0002 instead of 0x0001)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut wire = fix.valid_commit_wire.clone();
        wire[1] = 0x02;
        verify_outcome(
            &fix.eval_on_targets("wire_wrong_protocol_version", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 10. Wrong wire_format tag (PrivateMessage 0x0002 on PublicMessage bytes)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut wire = fix.valid_commit_wire.clone();
        wire[3] = 0x02;
        verify_outcome(
            &fix.eval_on_targets("wire_wrong_wire_format_priv_tag", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 11. Unknown wire_format tag (0x0099)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut wire = fix.valid_commit_wire.clone();
        wire[3] = 0x99;
        verify_outcome(
            &fix.eval_on_targets("wire_wrong_wire_format_unknown", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // =========================================================================
    // B. Framing, Epoch, Group ID, Signature, MAC & AEAD Integrity (11 cases)
    // =========================================================================

    // 12. Wrong epoch (future epoch + 1, validly signed & MACed)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(12);
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch + 1,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(Commit {
                proposals: vec![],
                path: None,
            })),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("msg_wrong_epoch_future", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 13. Stale commit from prior epoch
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = fix.stale_commit_wire.clone();
        verify_outcome(
            &fix.eval_on_targets("msg_wrong_epoch_stale", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 14. Wrong group_id (validly signed & MACed)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(14);
        let content = FramedContent {
            group_id: b"wrong-group-id".to_vec(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(Commit {
                proposals: vec![],
                path: None,
            })),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("msg_wrong_group_id", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 15. Invalid signature on PublicMessage Commit (with RECOMPUTED valid membership_tag!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(mut pm),
            ..
        } = MlsMessage::from_bytes(&fix.valid_commit_wire).unwrap()
        else {
            panic!("pm");
        };
        pm.auth.signature[0] ^= 0x01;
        fix.recompute_membership_tag(&mut pm);
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(pm),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("msg_invalid_signature_commit", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 16. Invalid membership_tag on PublicMessage Commit
    {
        let fix = LiveFixture::build(suite, next_salt());
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(mut pm),
            ..
        } = MlsMessage::from_bytes(&fix.valid_commit_wire).unwrap()
        else {
            panic!("pm");
        };
        pm.membership_tag.as_mut().unwrap()[0] ^= 0x80;
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(pm),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("msg_invalid_membership_tag", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 17. Tampered confirmation_tag (with valid signature & RECOMPUTED valid membership_tag!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(mut pm),
            ..
        } = MlsMessage::from_bytes(&fix.valid_commit_wire).unwrap()
        else {
            panic!("pm");
        };
        pm.auth.confirmation_tag.as_mut().unwrap()[0] ^= 0x40;
        fix.recompute_membership_tag(&mut pm);
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(pm),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("msg_tampered_confirmation_tag", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 18. PublicMessage carrying ContentType::Application (forbidden by RFC 9420 §6.2!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(18);
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Application(b"forbidden-plaintext-app".to_vec()),
        };
        let wire = fix.sign_and_mac_public_raw(content, None, &mut rng);
        verify_outcome(
            &fix.eval_on_targets("msg_public_application_forbidden", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 19. PrivateMessage Application with NONZERO padding bytes (RFC 9420 §6.3.1!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = build_nonzero_padding_private_app(&fix);
        verify_outcome(
            &fix.eval_on_targets("priv_nonzero_padding_app", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 20. PrivateMessage tampered AEAD ciphertext
    {
        let fix = LiveFixture::build(suite, next_salt());
        let MlsMessage {
            body: MlsMessageBody::PrivateMessage(mut pm),
            ..
        } = MlsMessage::from_bytes(&fix.valid_app_wire).unwrap()
        else {
            panic!("priv");
        };
        let last = pm.ciphertext.len() - 1;
        pm.ciphertext[last] ^= 0x01;
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PrivateMessage(pm),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("priv_tampered_ciphertext", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 21. PrivateMessage tampered encrypted_sender_data
    {
        let fix = LiveFixture::build(suite, next_salt());
        let MlsMessage {
            body: MlsMessageBody::PrivateMessage(mut pm),
            ..
        } = MlsMessage::from_bytes(&fix.valid_app_wire).unwrap()
        else {
            panic!("priv");
        };
        pm.encrypted_sender_data[0] ^= 0x01;
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PrivateMessage(pm),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("priv_tampered_sender_data", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 22. PrivateMessage replay (same valid ciphertext delivered twice!)
    {
        let mut fix = LiveFixture::build(suite, next_salt());
        let wire = fix.valid_app_wire.clone();
        // First delivery MUST succeed on every target
        for t in &mut fix.targets {
            assert_eq!(t.decrypt_app(&wire), b"baseline-app-payload");
        }
        // Second delivery MUST fail on every target!
        verify_outcome(
            &fix.eval_on_targets("priv_app_replay", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // =========================================================================
    // C. RFC 9420 §12 Commit & Proposal Semantic Mutations (11 cases)
    //    (ALL validly signed + validly membership-MACed!)
    // =========================================================================

    // 23. Duplicate Remove proposals for the same leaf in one Commit
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(23);
        let commit = Commit {
            proposals: vec![
                ProposalOrRef::Proposal(Box::new(Proposal::Remove(1))),
                ProposalOrRef::Proposal(Box::new(Proposal::Remove(1))),
            ],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_duplicate_remove_proposals", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 24. Duplicate Add proposals for the same KeyPackage in one Commit
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(24);
        let MlsMessage {
            body: MlsMessageBody::KeyPackage(kp),
            ..
        } = MlsMessage::from_bytes(&fix.valid_kp_wire).unwrap()
        else {
            panic!("kp");
        };
        let commit = Commit {
            proposals: vec![
                ProposalOrRef::Proposal(Box::new(Proposal::Add(kp.clone()))),
                ProposalOrRef::Proposal(Box::new(Proposal::Add(kp))),
            ],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_duplicate_add_proposals", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 25. Update + Remove conflict targeting the same leaf in one Commit (RFC 9420 §12.2)
    {
        let mut fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(25);
        // Peer 1 (rmls-rc) issues a real Update proposal; all targets queue it
        // Use committer's cloned leaf 0? No: committer cannot commit own Update, so let's have
        // targets[0] (which is rmls-rc at leaf 1) issue a real Update proposal, deliver it to
        // targets[1..], and have committer (leaf 0) reference it AND Remove(1) in one Commit!
        // Even simpler: have a temporary rmls peer? No, leaf 1 IS targets[0], and we can construct
        // a real Update proposal from committer (leaf 0) AND Remove(0) — Wait: both are invalid,
        // so let's instead create a separate fixture where leaf 1 is an RmlsPeer we also keep!
        // Here targets[0] IS RmlsPeer<RustCryptoProvider>, so let's build a real Update proposal
        // from leaf 1 by spawning a helper group? Actually even cleaner: targets already includes
        // committer's peers. Let's have committer propose an Add? No, we want Update + Remove on
        // the SAME non-committer leaf! Let's build a 5-member fixture where leaf 1 is a helper
        // RmlsPeer, leaf 1 issues `propose_update`, every target processes it, and committer
        // builds a validly-signed Commit referencing that Update + inline Remove(1)!
        let mut helper = RmlsPeer::<RustCryptoProvider>::new(
            ImplKind::RmlsRustCrypto,
            suite,
            b"conflict-helper",
            55_025,
        );
        let h_kp = helper.create_key_package();
        let cb_h = fix.committer.commit_add(&h_kp, false);
        for t in &mut fix.targets {
            t.process_commit(&cb_h.commit_wire, false);
        }
        helper.join_welcome(cb_h.welcome_wire.as_ref().unwrap());
        let helper_leaf = helper.own_leaf();

        // Refresh snapshot after adding helper
        let mac_key = [0x42u8; 32];
        let snap_bytes = fix.committer.group.as_ref().unwrap().snapshot(&mac_key).unwrap();
        fix.snap = decode_snapshot::<RustCryptoProvider>(snap_bytes.as_slice(), &mac_key, None, 0)
            .unwrap();

        let (upd_wire, upd_ref) = helper
            .group
            .as_mut()
            .unwrap()
            .propose_update(None, None, None, vec![], false, &mut rng)
            .expect("helper update proposal");
        for t in &mut fix.targets {
            t.process_proposal(&upd_wire);
        }

        let commit = Commit {
            proposals: vec![
                ProposalOrRef::Reference(upd_ref),
                ProposalOrRef::Proposal(Box::new(Proposal::Remove(helper_leaf))),
            ],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_remove_and_update_conflict", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 26. Committer removing themselves (Remove(own_leaf) in Commit, RFC 9420 §12.2)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(26);
        let commit = Commit {
            proposals: vec![ProposalOrRef::Proposal(Box::new(Proposal::Remove(0)))],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_self_remove_conflict", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 27. Invalid sender leaf (out-of-bounds Sender::Member(999))
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(27);
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(999),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(Commit {
                proposals: vec![],
                path: None,
            })),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_invalid_sender_leaf_oob", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 28. Commit containing Remove(target) with missing UpdatePath (RFC 9420 §12.4.1!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(28);
        let commit = Commit {
            proposals: vec![ProposalOrRef::Proposal(Box::new(Proposal::Remove(1)))],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_remove_missing_update_path", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 29. Commit with tampered UpdatePath leaf parent_hash (leaf re-signed, commit re-signed, MAC recomputed!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(29);
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(mut pm),
            ..
        } = MlsMessage::from_bytes(&fix.valid_commit_wire).unwrap()
        else {
            panic!("pm");
        };
        if let FramedContentBody::Commit(ref mut c) = pm.content.body {
            let up = c.path.as_mut().expect("update path");
            if let LeafNodeSource::Commit(ref mut ph) = up.leaf_node.leaf_node_source {
                if ph.is_empty() {
                    *ph = vec![0xAA; cs.hash_len()];
                } else {
                    ph[0] ^= 0xFF;
                }
            }
            let leaf_tbs = up
                .leaf_node
                .encode_tbs(Some(&fix.snap.group_context.group_id), Some(0))
                .unwrap();
            up.leaf_node.signature = sign_with_label::<RustCryptoProvider>(
                cs,
                &fix.committer.sig_seed,
                b"LeafNodeTBS",
                &leaf_tbs,
                &mut rng,
            )
            .unwrap();
        }
        let wire = fix.sign_and_mac_public_msg(
            pm.content,
            pm.auth.confirmation_tag,
            &mut rng,
        );
        verify_outcome(
            &fix.eval_on_targets("commit_tampered_update_path_parent_hash", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 30. Member Commit carrying ExternalInit proposal (forbidden by RFC 9420 §12.2!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(30);
        let commit = Commit {
            proposals: vec![ProposalOrRef::Proposal(Box::new(Proposal::ExternalInit(
                vec![0x11; 32],
            )))],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_member_with_external_init", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 31. ReInit combined with another proposal in the same Commit (RFC 9420 §12.1.5!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(31);
        let reinit = Proposal::ReInit(ReInitProposal {
            group_id: b"reinit-conflict".to_vec(),
            version: ProtocolVersion::Mls10,
            cipher_suite: cs,
            extensions: vec![],
        });
        let commit = Commit {
            proposals: vec![
                ProposalOrRef::Proposal(Box::new(reinit)),
                ProposalOrRef::Proposal(Box::new(Proposal::Remove(1))),
            ],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_reinit_with_other_proposal", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 32. Remove proposal targeting an out-of-bounds leaf index (validly signed & MACed!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(32);
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Proposal(Box::new(Proposal::Remove(99))),
        };
        let wire = fix.sign_and_mac_public_msg(content, None, &mut rng);
        verify_outcome(
            &fix.eval_on_targets("proposal_remove_oob_leaf", TargetOp::ProcessMessage, &wire),
            ParityPolicy::RmlsStricter {
                openmls_may_accept: true,
                mlsrs_may_accept: true,
                reason: "RFC 9420 §12.1.3: rmls eagerly validates Remove target bounds on proposal receipt; OpenMLS and mls-rs defer bounds checks to Commit processing (covered by commit_remove_oob_leaf)",
            },
        );
        count += 1;
    }

    // 33. Update proposal carrying LeafNodeSource::KeyPackage instead of Update (validly signed!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(33);
        let mut bad_leaf = fix.snap.tree.leaf(0).unwrap().clone();
        let mut ikm = [0u8; 32];
        rng.fill_bytes(&mut ikm);
        let (_, new_pk) = hpke::derive_key_pair::<RustCryptoProvider>(cs, &ikm).unwrap();
        bad_leaf.encryption_key = new_pk;
        let now = now_secs();
        bad_leaf.leaf_node_source = LeafNodeSource::KeyPackage(Lifetime {
            not_before: now.saturating_sub(60),
            not_after: now + 3600,
        });
        let ltbs = bad_leaf.encode_tbs(None, None).unwrap();
        bad_leaf.signature = sign_with_label::<RustCryptoProvider>(
            cs,
            &fix.committer.sig_seed,
            b"LeafNodeTBS",
            &ltbs,
            &mut rng,
        )
        .unwrap();
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Proposal(Box::new(Proposal::Update(Box::new(bad_leaf)))),
        };
        let wire = fix.sign_and_mac_public_msg(content, None, &mut rng);
        verify_outcome(
            &fix.eval_on_targets("proposal_update_wrong_leaf_source", TargetOp::ProcessMessage, &wire),
            ParityPolicy::RmlsStricter {
                openmls_may_accept: false,
                mlsrs_may_accept: true,
                reason: "RFC 9420 §12.1.2/§7.2: rmls and OpenMLS reject Update with KeyPackage LeafNodeSource at proposal receipt; mls-rs 0.58 defers leaf source validation to Commit",
            },
        );
        count += 1;
    }

    // =========================================================================
    // D. External Commit & GroupInfo Mutations (6 cases)
    // =========================================================================

    // 34. ExternalCommit missing ExternalInit proposal (validly signed NewMemberCommit!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(34);
        let mut joiner = RmlsPeer::<RustCryptoProvider>::new(
            ImplKind::RmlsRustCrypto,
            suite,
            b"ext-bad-1",
            60_034,
        );
        let ext_wire = joiner.external_join(&fix.valid_group_info_wire);
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(mut pm),
            ..
        } = MlsMessage::from_bytes(&ext_wire).unwrap()
        else {
            panic!("pm");
        };
        if let FramedContentBody::Commit(ref mut c) = pm.content.body {
            c.proposals.clear(); // strip ExternalInit!
        }
        let auth = sign_framed_content::<RustCryptoProvider>(
            cs,
            WireFormat::PublicMessage,
            pm.content,
            Some(&fix.snap.group_context),
            pm.auth.confirmation_tag,
            &joiner.sig_seed,
            &mut rng,
        )
        .unwrap();
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(Box::new(PublicMessage {
                content: auth.content,
                auth: auth.auth,
                membership_tag: None,
            })),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("ext_commit_missing_external_init", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 35. ExternalCommit missing UpdatePath (validly signed NewMemberCommit with ExternalInit!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(35);
        let mut joiner = RmlsPeer::<RustCryptoProvider>::new(
            ImplKind::RmlsRustCrypto,
            suite,
            b"ext-bad-2",
            60_035,
        );
        let ext_wire = joiner.external_join(&fix.valid_group_info_wire);
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(mut pm),
            ..
        } = MlsMessage::from_bytes(&ext_wire).unwrap()
        else {
            panic!("pm");
        };
        if let FramedContentBody::Commit(ref mut c) = pm.content.body {
            c.path = None; // strip UpdatePath!
        }
        let auth = sign_framed_content::<RustCryptoProvider>(
            cs,
            WireFormat::PublicMessage,
            pm.content,
            Some(&fix.snap.group_context),
            pm.auth.confirmation_tag,
            &joiner.sig_seed,
            &mut rng,
        )
        .unwrap();
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(Box::new(PublicMessage {
                content: auth.content,
                auth: auth.auth,
                membership_tag: None,
            })),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("ext_commit_missing_update_path", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 36. GroupInfo with bad tree_hash (valid GroupInfo signature!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(36);
        let MlsMessage {
            body: MlsMessageBody::GroupInfo(mut gi),
            ..
        } = MlsMessage::from_bytes(&fix.valid_group_info_wire).unwrap()
        else {
            panic!("gi");
        };
        gi.group_context.tree_hash[0] ^= 0xFF;
        let tbs = gi.encode_tbs().unwrap();
        gi.signature = sign_with_label::<RustCryptoProvider>(
            cs,
            &fix.committer.sig_seed,
            b"GroupInfoTBS",
            &tbs,
            &mut rng,
        )
        .unwrap();
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::GroupInfo(gi),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("group_info_bad_tree_hash", TargetOp::ExternalJoin, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 37. GroupInfo with tampered RatchetTree parent_hash (recomputed tree_hash + valid sig!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = mutate_tree_in_group_info(
            cs,
            &fix.valid_group_info_wire,
            &fix.committer.sig_seed,
            true,
            |nodes| {
                // Find the first non-blank ParentNode and corrupt its parent_hash!
                let p = nodes
                    .iter_mut()
                    .filter_map(|o| match o.as_mut() {
                        Some(Node::Parent(p)) => Some(p),
                        _ => None,
                    })
                    .next()
                    .expect("fixture has populated parent node");
                if p.parent_hash.is_empty() {
                    p.parent_hash = vec![0xDE; cs.hash_len()];
                } else {
                    p.parent_hash[0] ^= 0xFF;
                }
            },
        );
        verify_outcome(
            &fix.eval_on_targets("group_info_bad_parent_hash", TargetOp::ExternalJoin, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 38. GroupInfo with tampered unmerged_leaves in RatchetTree (leaf outside parent's subtree,
    //     strictly ascending so wire decode succeeds, with tree_hash recomputed + valid sig!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = mutate_tree_in_group_info(
            cs,
            &fix.valid_group_info_wire,
            &fix.committer.sig_seed,
            true,
            |nodes| {
                // Node index 1 is the parent of leaves {0, 1}. Injecting leaf 2 (which is outside
                // node 1's subtree!) violates RFC 9420 §7.8 while remaining strictly ascending.
                let Some(Some(Node::Parent(p))) = nodes.get_mut(1) else {
                    panic!("fixture must have populated parent at node 1");
                };
                if !p.unmerged_leaves.contains(&2) {
                    p.unmerged_leaves.push(2);
                    p.unmerged_leaves.sort_unstable();
                }
            },
        );
        verify_outcome(
            &fix.eval_on_targets("group_info_tampered_unmerged_leaves", TargetOp::ExternalJoin, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 39. GroupInfo missing ExternalPub extension (valid sig!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(39);
        let MlsMessage {
            body: MlsMessageBody::GroupInfo(mut gi),
            ..
        } = MlsMessage::from_bytes(&fix.valid_group_info_wire).unwrap()
        else {
            panic!("gi");
        };
        gi.extensions
            .retain(|e| e.extension_type != Extension::EXTERNAL_PUB);
        let tbs = gi.encode_tbs().unwrap();
        gi.signature = sign_with_label::<RustCryptoProvider>(
            cs,
            &fix.committer.sig_seed,
            b"GroupInfoTBS",
            &tbs,
            &mut rng,
        )
        .unwrap();
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::GroupInfo(gi),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("group_info_missing_external_pub", TargetOp::ExternalJoin, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // =========================================================================
    // E. KeyPackage & Welcome Mutations (12 cases)
    // =========================================================================

    // 40. KeyPackage mismatched cipher suite
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut other = RmlsPeer::<RustCryptoProvider>::new(
            ImplKind::RmlsRustCrypto,
            other_suite as u16,
            b"wrong-suite-kp",
            70_040,
        );
        let wire = other.create_key_package();
        verify_outcome(
            &fix.eval_on_targets("kp_mismatched_cipher_suite", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 41. KeyPackage bad capabilities (omits group's cipher suite!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = build_mutated_key_package(cs, 70_041, |kp| {
            kp.leaf_node.capabilities.cipher_suites = vec![other_suite as u16];
        });
        verify_outcome(
            &fix.eval_on_targets("kp_bad_capabilities_missing_suite", TargetOp::CommitAdd, &wire),
            ParityPolicy::RmlsStricter {
                openmls_may_accept: false,
                mlsrs_may_accept: true,
                reason: "RFC 9420 §7.2/§12.1.1: rmls and OpenMLS enforce leaf_node.capabilities.cipher_suites contains group suite; mls-rs 0.58 does not enforce this on add_member",
            },
        );
        count += 1;
    }

    // 42. KeyPackage expired lifetime (not_before=1000, not_after=2000)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = build_mutated_key_package(cs, 70_042, |kp| {
            kp.leaf_node.leaf_node_source = LeafNodeSource::KeyPackage(Lifetime {
                not_before: 1_000,
                not_after: 2_000,
            });
        });
        verify_outcome(
            &fix.eval_on_targets("kp_expired_lifetime", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 43. KeyPackage inverted lifetime (not_before > not_after)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let now = now_secs();
        let wire = build_mutated_key_package(cs, 70_043, |kp| {
            kp.leaf_node.leaf_node_source = LeafNodeSource::KeyPackage(Lifetime {
                not_before: now + 10_000,
                not_after: now + 1_000,
            });
        });
        verify_outcome(
            &fix.eval_on_targets("kp_inverted_lifetime", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 44. KeyPackage init_key == leaf_node.encryption_key (RFC 9420 §10.1 MUST be distinct!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = build_mutated_key_package(cs, 70_044, |kp| {
            kp.init_key = kp.leaf_node.encryption_key.clone();
        });
        verify_outcome(
            &fix.eval_on_targets("kp_init_key_equals_enc_key", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 45. KeyPackage wrong LeafNodeSource (Update instead of KeyPackage!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = build_mutated_key_package(cs, 70_045, |kp| {
            kp.leaf_node.leaf_node_source = LeafNodeSource::Update;
        });
        verify_outcome(
            &fix.eval_on_targets("kp_wrong_leaf_source", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 46. KeyPackage invalid signature
    {
        let fix = LiveFixture::build(suite, next_salt());
        let MlsMessage {
            body: MlsMessageBody::KeyPackage(mut kp),
            ..
        } = MlsMessage::from_bytes(&fix.valid_kp_wire).unwrap()
        else {
            panic!("kp");
        };
        kp.signature[0] ^= 0x01;
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::KeyPackage(kp),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("kp_invalid_signature", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 47. Welcome mismatched cipher suite
    test_welcome_mutation(
        suite,
        "welcome_mismatched_cipher_suite",
        next_salt(),
        ParityPolicy::AllReject,
        |_, _, _, _, _, w| {
            let MlsMessage {
                body: MlsMessageBody::Welcome(mut wel),
                ..
            } = MlsMessage::from_bytes(&w).unwrap()
            else {
                panic!("wel");
            };
            wel.cipher_suite = other_suite;
            MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::Welcome(wel),
            }
            .to_bytes()
            .unwrap()
        },
    );
    count += 1;

    // 48. Welcome corrupted encrypted_group_secrets ciphertext
    test_welcome_mutation(
        suite,
        "welcome_corrupted_encrypted_group_secrets",
        next_salt(),
        ParityPolicy::AllReject,
        |_, _, _, _, _, w| {
            let MlsMessage {
                body: MlsMessageBody::Welcome(mut wel),
                ..
            } = MlsMessage::from_bytes(&w).unwrap()
            else {
                panic!("wel");
            };
            for s in &mut wel.secrets {
                let last = s.encrypted_group_secrets.ciphertext.len() - 1;
                s.encrypted_group_secrets.ciphertext[last] ^= 0x01;
            }
            MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::Welcome(wel),
            }
            .to_bytes()
            .unwrap()
        },
    );
    count += 1;

    // 49. Welcome corrupted encrypted_group_info
    test_welcome_mutation(
        suite,
        "welcome_corrupted_encrypted_group_info",
        next_salt(),
        ParityPolicy::AllReject,
        |_, _, _, _, _, w| {
            let MlsMessage {
                body: MlsMessageBody::Welcome(mut wel),
                ..
            } = MlsMessage::from_bytes(&w).unwrap()
            else {
                panic!("wel");
            };
            let last = wel.encrypted_group_info.len() - 1;
            wel.encrypted_group_info[last] ^= 0x01;
            MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::Welcome(wel),
            }
            .to_bytes()
            .unwrap()
        },
    );
    count += 1;

    // 50. Welcome with validly HPKE-encrypted & signed GroupInfo carrying a BAD tree_hash!
    test_welcome_mutation(
        suite,
        "welcome_bad_tree_hash",
        next_salt(),
        ParityPolicy::AllReject,
        |cs, sig_seed, gc, tree, added, _| {
            build_reencrypted_welcome(cs, sig_seed, gc, tree, added, |gi| {
                gi.group_context.tree_hash[0] ^= 0xFF;
            })
        },
    );
    count += 1;

    // 51. Welcome with validly HPKE-encrypted & signed GroupInfo carrying a BAD parent_hash
    //     in RatchetTree (with tree_hash RECOMPUTED so tree_hash passes and parent-hash check catches it!)
    test_welcome_mutation(
        suite,
        "welcome_bad_parent_hash",
        next_salt(),
        ParityPolicy::AllReject,
        |cs, sig_seed, gc, tree, added, _| {
            build_reencrypted_welcome(cs, sig_seed, gc, tree, added, |gi| {
                let rt_ext = gi
                    .extensions
                    .iter_mut()
                    .find(|e| e.extension_type == Extension::RATCHET_TREE)
                    .unwrap();
                let t = RatchetTree::decode_wire(&rt_ext.extension_data).unwrap();
                let mut nodes: Vec<Option<Node>> = t
                    .nodes()
                    .iter()
                    .map(|o| o.as_ref().map(|a| (**a).clone()))
                    .collect();
                let p = nodes
                    .iter_mut()
                    .filter_map(|o| match o.as_mut() {
                        Some(Node::Parent(p)) => Some(p),
                        _ => None,
                    })
                    .next()
                    .expect("populated parent node");
                if p.parent_hash.is_empty() {
                    p.parent_hash = vec![0xDE; cs.hash_len()];
                } else {
                    p.parent_hash[0] ^= 0xFF;
                }
                let mutated_wire = encode_tree_nodes(&nodes);
                rt_ext.extension_data = mutated_wire.clone();
                let mut mt = RatchetTree::decode_wire(&mutated_wire).unwrap();
                gi.group_context.tree_hash = mt
                    .compute_and_cache_tree_hash::<RustCryptoProvider>(cs)
                    .unwrap();
            })
        },
    );
    count += 1;

    // =========================================================================
    // F. Additional Adversarial RFC 9420 Semantic Cases (12 cases -> 63 total)
    // =========================================================================

    // 52. Inline Remove(99) inside a Commit (ALL implementations MUST reject at Commit time!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(52);
        let commit = Commit {
            proposals: vec![ProposalOrRef::Proposal(Box::new(Proposal::Remove(99)))],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_remove_oob_leaf", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 53. Commit adding KeyPackage that reuses an existing member's signature_key (RFC 9420 §7.3!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let existing_sig_key = fix.snap.tree.leaf(0).unwrap().signature_key.clone();
        let mut rng = NegRng(53);
        let mut init_ikm = [0u8; 32];
        let mut leaf_ikm = [0u8; 32];
        rng.fill_bytes(&mut init_ikm);
        rng.fill_bytes(&mut leaf_ikm);
        let (_, init_pk) = hpke::derive_key_pair::<RustCryptoProvider>(cs, &init_ikm).unwrap();
        let (_, leaf_pk) = hpke::derive_key_pair::<RustCryptoProvider>(cs, &leaf_ikm).unwrap();
        let now = now_secs();
        let mut leaf = LeafNode {
            encryption_key: leaf_pk,
            signature_key: existing_sig_key,
            credential: Credential::Basic(b"dup-sig-kp".to_vec()),
            capabilities: Capabilities {
                versions: vec![ProtocolVersion::Mls10 as u16],
                cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
                extensions: vec![Extension::APP_DATA_DICTIONARY, Extension::LAST_RESORT_LEGACY, 0xff01],
                proposals: vec![8, 9, 10],
                credentials: vec![Credential::BASIC_TYPE],
            },
            leaf_node_source: LeafNodeSource::KeyPackage(Lifetime {
                not_before: now.saturating_sub(3600),
                not_after: now + 604_800,
            }),
            extensions: vec![],
            signature: vec![],
        };
        let ltbs = leaf.encode_tbs(None, None).unwrap();
        leaf.signature = sign_with_label::<RustCryptoProvider>(
            cs,
            &fix.committer.sig_seed,
            b"LeafNodeTBS",
            &ltbs,
            &mut rng,
        )
        .unwrap();
        let mut kp = KeyPackage {
            version: ProtocolVersion::Mls10,
            cipher_suite: cs,
            init_key: init_pk,
            leaf_node: leaf,
            extensions: vec![],
            signature: vec![],
        };
        let ktbs = kp.encode_tbs().unwrap();
        kp.signature = sign_with_label::<RustCryptoProvider>(
            cs,
            &fix.committer.sig_seed,
            b"KeyPackageTBS",
            &ktbs,
            &mut rng,
        )
        .unwrap();
        let kp_wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::KeyPackage(Box::new(kp)),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("kp_duplicate_sig_key_in_tree", TargetOp::CommitAdd, &kp_wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 54. Commit adding KeyPackage that reuses an existing member's encryption_key (RFC 9420 §7.3!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let existing_enc_key = fix.snap.tree.leaf(0).unwrap().encryption_key.clone();
        let kp_wire = build_mutated_key_package(cs, 70_054, |kp| {
            kp.leaf_node.encryption_key = existing_enc_key;
        });
        verify_outcome(
            &fix.eval_on_targets("kp_duplicate_enc_key_in_tree", TargetOp::CommitAdd, &kp_wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 55. Commit with GroupContextExtensions introducing an unsupported extension type (0xFFEE)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(55);
        let commit = Commit {
            proposals: vec![ProposalOrRef::Proposal(Box::new(
                Proposal::GroupContextExtensions(vec![Extension {
                    extension_type: 0xFFEE,
                    extension_data: vec![1, 2, 3],
                }]),
            ))],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_gce_unsupported_extension", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 56. Commit referencing an unknown ProposalRef (not in pending queue)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(56);
        let commit = Commit {
            proposals: vec![ProposalOrRef::Reference(vec![0xAB; cs.hash_len()])],
            path: None,
        };
        let content = FramedContent {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            sender: Sender::Member(0),
            authenticated_data: vec![],
            body: FramedContentBody::Commit(Box::new(commit)),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_unknown_proposal_ref", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 57. KeyPackage with duplicate extension type (two LAST_RESORT extensions, RFC 9420 §10.1!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = build_mutated_key_package(cs, 70_057, |kp| {
            kp.extensions = vec![
                Extension {
                    extension_type: Extension::LAST_RESORT_LEGACY,
                    extension_data: vec![],
                },
                Extension {
                    extension_type: Extension::LAST_RESORT_LEGACY,
                    extension_data: vec![],
                },
            ];
        });
        verify_outcome(
            &fix.eval_on_targets("kp_duplicate_extension_type", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 58. KeyPackage with wrong-site extension (RATCHET_TREE inside LeafNode, RFC 9420 §17.3!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = build_mutated_key_package(cs, 70_058, |kp| {
            kp.leaf_node.extensions = vec![Extension {
                extension_type: Extension::RATCHET_TREE,
                extension_data: vec![0x00],
            }];
        });
        verify_outcome(
            &fix.eval_on_targets("kp_wrong_site_extension_in_leaf", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 59. KeyPackage with future not_before lifetime (not yet valid!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let now = now_secs();
        let wire = build_mutated_key_package(cs, 70_059, |kp| {
            kp.leaf_node.leaf_node_source = LeafNodeSource::KeyPackage(Lifetime {
                not_before: now + 86_400,
                not_after: now + 172_800,
            });
        });
        verify_outcome(
            &fix.eval_on_targets("kp_future_lifetime", TargetOp::CommitAdd, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 60. ExternalCommit with duplicate ExternalInit proposals (RFC 9420 §12.4.3.2!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(60);
        let mut joiner = RmlsPeer::<RustCryptoProvider>::new(
            ImplKind::RmlsRustCrypto,
            suite,
            b"ext-dup-init",
            60_060,
        );
        let ext_wire = joiner.external_join(&fix.valid_group_info_wire);
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(mut pm),
            ..
        } = MlsMessage::from_bytes(&ext_wire).unwrap()
        else {
            panic!("pm");
        };
        if let FramedContentBody::Commit(ref mut c) = pm.content.body {
            let first = c.proposals[0].clone();
            c.proposals.push(first);
        }
        let auth = sign_framed_content::<RustCryptoProvider>(
            cs,
            WireFormat::PublicMessage,
            pm.content,
            Some(&fix.snap.group_context),
            pm.auth.confirmation_tag,
            &joiner.sig_seed,
            &mut rng,
        )
        .unwrap();
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PublicMessage(Box::new(PublicMessage {
                content: auth.content,
                auth: auth.auth,
                membership_tag: None,
            })),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("ext_commit_duplicate_external_init", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 61. GroupInfo with invalid signature
    {
        let fix = LiveFixture::build(suite, next_salt());
        let MlsMessage {
            body: MlsMessageBody::GroupInfo(mut gi),
            ..
        } = MlsMessage::from_bytes(&fix.valid_group_info_wire).unwrap()
        else {
            panic!("gi");
        };
        gi.signature[0] ^= 0x01;
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::GroupInfo(gi),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("group_info_invalid_signature", TargetOp::ExternalJoin, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 62. Welcome with validly HPKE-encrypted & validly signed GroupInfo carrying a BAD confirmation_tag!
    test_welcome_mutation(
        suite,
        "welcome_bad_confirmation_tag",
        next_salt(),
        ParityPolicy::AllReject,
        |cs, sig_seed, gc, tree, added, _| {
            let mut rng = NegRng(0xBAD_7A6);
            let mut init_secret = vec![0u8; cs.hash_len()];
            let mut commit_secret = vec![0u8; cs.hash_len()];
            let zero_psk = vec![0u8; cs.hash_len()];
            rng.fill_bytes(&mut init_secret);
            rng.fill_bytes(&mut commit_secret);
            let gc_bytes = gc.to_bytes().unwrap();
            let epoch_secrets = EpochSecrets::derive::<RustCryptoProvider>(
                cs,
                &init_secret,
                &commit_secret,
                &zero_psk,
                &gc_bytes,
            )
            .unwrap();
            let mut bad_tag = rmls::key_schedule::compute_confirmation_tag::<RustCryptoProvider>(
                cs,
                epoch_secrets.confirmation_key.as_slice(),
                &gc.confirmed_transcript_hash,
            )
            .unwrap();
            bad_tag[0] ^= 0xFF;
            let mut gi = GroupInfo {
                group_context: gc.clone(),
                extensions: vec![Extension {
                    extension_type: Extension::RATCHET_TREE,
                    extension_data: tree.encode_wire().unwrap(),
                }],
                confirmation_tag: bad_tag,
                signer: 0,
                signature: Vec::new(),
            };
            let tbs = gi.encode_tbs().unwrap();
            gi.signature = sign_with_label::<RustCryptoProvider>(
                cs,
                sig_seed,
                b"GroupInfoTBS",
                &tbs,
                &mut rng,
            )
            .unwrap();
            let welcome = make_welcome::<RustCryptoProvider>(
                cs,
                &gi,
                &epoch_secrets,
                added,
                0,
                &[],
                &[],
                &mut rng,
            )
            .unwrap();
            MlsMessage {
                version: ProtocolVersion::Mls10,
                body: MlsMessageBody::Welcome(Box::new(welcome)),
            }
            .to_bytes()
            .unwrap()
        },
    );
    count += 1;

    // 63. PrivateMessage Commit (handshake ratchet) with NONZERO padding bytes (RFC 9420 §6.3.1!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(63);
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(pm),
            ..
        } = MlsMessage::from_bytes(&fix.valid_commit_wire).unwrap()
        else {
            panic!("pm");
        };
        let auth = sign_framed_content::<RustCryptoProvider>(
            cs,
            WireFormat::PrivateMessage,
            pm.content,
            Some(&fix.snap.group_context),
            pm.auth.confirmation_tag,
            &fix.committer.sig_seed,
            &mut rng,
        )
        .unwrap();
        let (generation, gk, _plan) = fix
            .snap
            .secret_tree
            .peek_send_key::<RustCryptoProvider>(fix.snap.own_leaf, ContentType::Commit)
            .unwrap();
        let mut reuse_guard = [0u8; 4];
        rng.fill_bytes(&mut reuse_guard);
        let nonce = apply_reuse_guard(gk.nonce.as_array(), &reuse_guard);
        let mut pt = Writer::new();
        auth.content.body.encode_body(&mut pt).unwrap();
        auth.auth.encode_for(ContentType::Commit, &mut pt).unwrap();
        pt.write_bytes(&[0x00, 0x01]); // NONZERO padding!
        let mut content_aad = Writer::new();
        content_aad
            .write_opaque(&fix.snap.group_context.group_id)
            .unwrap();
        content_aad.write_u64(fix.snap.group_context.epoch);
        ContentType::Commit.encode(&mut content_aad).unwrap();
        content_aad.write_opaque(&[]).unwrap();
        let ciphertext = RustCryptoProvider::aead_seal(
            cs,
            gk.key.as_slice(),
            nonce.as_slice(),
            content_aad.as_slice(),
            pt.as_slice(),
        )
        .unwrap();
        let sample_len = cs.hash_len().min(ciphertext.len());
        let sample = &ciphertext[..sample_len];
        let sd_key = rmls::crypto::expand_with_label::<RustCryptoProvider>(
            cs,
            fix.snap.epoch_secrets.sender_data_secret.as_slice(),
            b"key",
            sample,
            cs.aead_key_len(),
        )
        .unwrap();
        let sd_nonce = rmls::crypto::expand_with_label::<RustCryptoProvider>(
            cs,
            fix.snap.epoch_secrets.sender_data_secret.as_slice(),
            b"nonce",
            sample,
            12,
        )
        .unwrap();
        let mut sd_aad = Writer::new();
        sd_aad
            .write_opaque(&fix.snap.group_context.group_id)
            .unwrap();
        sd_aad.write_u64(fix.snap.group_context.epoch);
        ContentType::Commit.encode(&mut sd_aad).unwrap();
        let sd = SenderData {
            leaf_index: fix.snap.own_leaf,
            generation,
            reuse_guard,
        };
        let encrypted_sender_data = RustCryptoProvider::aead_seal(
            cs,
            sd_key.as_slice(),
            sd_nonce.as_slice(),
            sd_aad.as_slice(),
            &sd.to_bytes().unwrap(),
        )
        .unwrap();
        let wire = MlsMessage {
            version: ProtocolVersion::Mls10,
            body: MlsMessageBody::PrivateMessage(Box::new(PrivateMessage {
                group_id: fix.snap.group_context.group_id.clone(),
                epoch: fix.snap.group_context.epoch,
                content_type: ContentType::Commit,
                authenticated_data: vec![],
                encrypted_sender_data,
                ciphertext,
            })),
        }
        .to_bytes()
        .unwrap();
        verify_outcome(
            &fix.eval_on_targets("priv_nonzero_padding_commit", TargetOp::ProcessMessage, &wire),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    let impls = target_kinds(suite)
        .iter()
        .map(|k| k.name())
        .collect::<Vec<_>>()
        .join("+");
    println!(
        "PASS negative differential suite={suite:#06x} cases={count} impls={impls}"
    );
    count
}
