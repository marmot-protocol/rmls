//! Negative (accept/reject) differential testing across `rmls-rc`, `rmls-libcrux`,
//! `OpenMLS`, and `mls-rs` (on classical suites `0x0001`, `0x0003`; 3-way on PQ suites
//! `0x0010`, `0x0020`).
//!
//! Generates live MLS wire artifacts from real active groups, verifies positive controls
//! for both normal API outputs and every hand-built artifact builder (no-op mutations),
//! then applies 63 targeted RFC 9420 wire-level and cryptographically-authentic semantic
//! mutations and asserts:
//! - 100% identical error variant between `rmls-rc` and `rmls-libcrux`;
//! - Exact expected `rmls::Error` variant (proving the named RFC check triggered, not a
//!   fallback path or confirmation-tag mismatch);
//! - Strict accept/reject parity against `OpenMLS` and `mls-rs`.

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::{Decode, Encode, Writer};
use rmls::commit::make_welcome;
use rmls::crypto::{CryptoProvider, LibcruxPqProvider, RustCryptoProvider, sign_with_label};
use rmls::framing::{
    AuthenticatedContent, FramedContent, FramedContentBody, MlsMessage, MlsMessageBody,
    PrivateMessage, PublicMessage, SenderData, protect_public_message, sign_framed_content,
    unprotect_private_message_peek_fast,
};
use rmls::hpke;
use rmls::key_schedule::{EpochSecrets, compute_membership_tag};
use rmls::proposals::{Commit, Proposal, ProposalOrRef, ReInitProposal};
use rmls::secret_tree::apply_reuse_guard;
use rmls::snapshot::{SnapshotData, decode_snapshot};
use rmls::tree::RatchetTree;
use rmls::tree_math;
use rmls::types::{
    Capabilities, CipherSuite, Credential, Extension, GroupContext, GroupInfo, KeyPackage,
    LeafNode, LeafNodeSource, Lifetime, Node, ProtocolVersion, Sender, UpdatePath, WireFormat,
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
    /// `rmls` MUST reject; exact accept/reject behavior of reference stacks is pinned so
    /// exemptions cannot silently go stale if a peer tightens validation.
    RmlsStricter {
        openmls_accepts: bool,
        mlsrs_accepts: bool,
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
    valid_priv_commit_wire: Vec<u8>,
    valid_app_wire: Vec<u8>,
    valid_group_info_wire: Vec<u8>,
    valid_kp_wire: Vec<u8>,
    snap: SnapshotData,
}

impl LiveFixture {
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

            // After adding peer 1, committer performs an Update so parent node 1 has a valid
            // non-empty parent_hash; subsequent adds create unmerged_leaves in parent nodes.
            if i == 1 {
                let upd = committer.commit_update(false);
                stale_commit_wire = upd.commit_wire.clone();
                for t in &mut targets {
                    t.process_commit(&upd.commit_wire, false);
                }
            }
        }

        let valid_group_info_wire = committer.export_group_info();
        let mac_key = [0x42u8; 32];
        let snap_bytes = committer
            .group
            .as_ref()
            .unwrap()
            .snapshot(&mac_key)
            .expect("snapshot");
        let snap =
            decode_snapshot::<RustCryptoProvider>(snap_bytes.as_slice(), &mac_key, None, 0)
                .expect("decode snapshot");

        // Build baseline valid PublicMessage Commit, PrivateMessage Commit, and PrivateMessage App
        // from isolated clones so committer's epoch/ratchets remain untouched.
        let mut pub_clone = committer.group.as_ref().unwrap().clone();
        let mut rng_pub = NegRng(0xCAFE ^ seed_salt);
        let st_commit = pub_clone
            .create_commit(vec![], false, vec![], false, None, &|_| None, &mut rng_pub)
            .expect("baseline public commit");
        let valid_commit_wire = st_commit.commit_message.expect("commit wire");
        let valid_app_wire = pub_clone
            .create_application_message(b"baseline-app-payload", vec![], &mut rng_pub)
            .expect("baseline app");

        let mut priv_clone = committer.group.as_ref().unwrap().clone();
        let mut rng_priv = NegRng(0xBEEF ^ seed_salt);
        let st_priv_commit = priv_clone
            .create_commit(vec![], false, vec![], true, None, &|_| None, &mut rng_priv)
            .expect("baseline private commit");
        let valid_priv_commit_wire = st_priv_commit.commit_message.expect("priv commit wire");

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
            valid_priv_commit_wire,
            valid_app_wire,
            valid_group_info_wire,
            valid_kp_wire,
            snap,
        }
    }

    fn baseline_update_path(&self) -> UpdatePath {
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(pm),
            ..
        } = MlsMessage::from_bytes(&self.valid_commit_wire).unwrap()
        else {
            panic!("baseline commit not PublicMessage");
        };
        let FramedContentBody::Commit(c) = pm.content.body else {
            panic!("baseline body not Commit");
        };
        c.path.expect("baseline commit must carry UpdatePath")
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

    /// Sign and compute a valid membership_tag even for `ContentType::Application`.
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

    fn eval_on_targets(mut self, name: &'static str, op: TargetOp, wire: &[u8]) -> NegOutcome {
        let mut results = Vec::with_capacity(self.targets.len());
        match op {
            TargetOp::ExternalJoin => {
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

/// Optional peer-side error substring assertions proving reference implementations
/// rejected for the intended semantic category (not an unrelated confirmation-tag or path error).
#[derive(Debug, Clone, Copy, Default)]
struct PeerErrCheck {
    openmls_contains: Option<&'static str>,
    mlsrs_contains: Option<&'static str>,
}

const ANY_PEER_ERR: PeerErrCheck = PeerErrCheck {
    openmls_contains: None,
    mlsrs_contains: None,
};

fn peer_err(openmls: &'static str, mlsrs: &'static str) -> PeerErrCheck {
    PeerErrCheck {
        openmls_contains: Some(openmls),
        mlsrs_contains: Some(mlsrs),
    }
}

fn verify_outcome(
    outcome: &NegOutcome,
    expected_rmls_err: &str,
    peer_check: PeerErrCheck,
    policy: ParityPolicy,
) {
    let mut rmls_rc: Option<&Result<(), String>> = None;
    let mut rmls_lc: Option<&Result<(), String>> = None;
    let mut openmls_res: Option<&Result<(), String>> = None;
    let mut mlsrs_res: Option<&Result<(), String>> = None;

    for (kind, res) in &outcome.results {
        match kind {
            ImplKind::RmlsRustCrypto => rmls_rc = Some(res),
            ImplKind::RmlsLibcruxPq => rmls_lc = Some(res),
            ImplKind::OpenMls => openmls_res = Some(res),
            ImplKind::MlsRs => mlsrs_res = Some(res),
            ImplKind::Zmls => {}
        }
    }

    let rc = rmls_rc.expect("rmls-rc present");
    let lc = rmls_lc.expect("rmls-libcrux present");

    // Invariant 1: rmls-rc and rmls-libcrux MUST return the exact same error variant!
    assert_eq!(
        rc, lc,
        "BACKEND PARITY FAILURE in '{}' (suite {:#06x}): rmls-rc={rc:?}, rmls-libcrux={lc:?}",
        outcome.name, outcome.suite
    );

    // Invariant 2: rmls MUST reject with the exact expected RFC error variant!
    let Err(err_str) = rc else {
        panic!(
            "RMLS ACCEPTED NEGATIVE CASE '{}' (suite {:#06x})! results={:?}",
            outcome.name, outcome.suite, outcome.results
        );
    };
    assert!(
        err_str.starts_with(expected_rmls_err),
        "WRONG RMLS ERROR in '{}' (suite {:#06x}): got '{err_str}', expected prefix '{expected_rmls_err}'",
        outcome.name,
        outcome.suite
    );

    match policy {
        ParityPolicy::AllReject => {
            for (kind, res) in &outcome.results {
                assert!(
                    res.is_err(),
                    "DIFFERENTIAL DIVERGENCE in '{}' (suite {:#06x}): {} ACCEPTED while rmls REJECTED ({err_str})! results={:?}",
                    outcome.name,
                    outcome.suite,
                    kind.name(),
                    outcome.results
                );
            }
            if let (Some(want), Some(Err(got))) = (peer_check.openmls_contains, openmls_res) {
                assert!(
                    got.contains(want),
                    "WRONG OpenMLS ERROR in '{}' (suite {:#06x}): got '{got}', expected to contain '{want}'",
                    outcome.name,
                    outcome.suite
                );
            }
            if let (Some(want), Some(Err(got))) = (peer_check.mlsrs_contains, mlsrs_res) {
                assert!(
                    got.contains(want),
                    "WRONG mls-rs ERROR in '{}' (suite {:#06x}): got '{got}', expected to contain '{want}'",
                    outcome.name,
                    outcome.suite
                );
            }
        }
        ParityPolicy::RmlsStricter {
            openmls_accepts,
            mlsrs_accepts,
            reason,
        } => {
            if let Some(res) = openmls_res {
                assert_eq!(
                    res.is_ok(),
                    openmls_accepts,
                    "STALE OR UNEXPECTED OpenMLS OUTCOME in '{}' (suite {:#06x}, reason: {reason}): got {res:?}, expected ok={openmls_accepts}",
                    outcome.name,
                    outcome.suite
                );
                if let (false, Some(want), Err(got)) =
                    (openmls_accepts, peer_check.openmls_contains, res)
                {
                    assert!(
                        got.contains(want),
                        "WRONG OpenMLS ERROR in '{}' (suite {:#06x}): got '{got}', expected to contain '{want}'",
                        outcome.name,
                        outcome.suite
                    );
                }
            }
            if let Some(res) = mlsrs_res {
                assert_eq!(
                    res.is_ok(),
                    mlsrs_accepts,
                    "STALE OR UNEXPECTED mls-rs OUTCOME in '{}' (suite {:#06x}, reason: {reason}): got {res:?}, expected ok={mlsrs_accepts}",
                    outcome.name,
                    outcome.suite
                );
                if let (false, Some(want), Err(got)) =
                    (mlsrs_accepts, peer_check.mlsrs_contains, res)
                {
                    assert!(
                        got.contains(want),
                        "WRONG mls-rs ERROR in '{}' (suite {:#06x}): got '{got}', expected to contain '{want}'",
                        outcome.name,
                        outcome.suite
                    );
                }
            }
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

/// Compute the RFC 9420 §7.8 root tree hash directly over raw `nodes` without running
/// `RatchetTree::decode_wire` validation (which eagerly rejects invalid `unmerged_leaves`).
fn raw_subtree_hash(cs: CipherSuite, nodes: &[Option<Node>], n_leaves: u32, x: u32) -> Vec<u8> {
    if tree_math::is_leaf(x) {
        let mut w = Writer::new();
        w.write_u8(1);
        w.write_u32(x / 2);
        match nodes.get(x as usize).and_then(|o| o.as_ref()) {
            Some(Node::Leaf(l)) => {
                w.write_u8(1);
                l.encode(&mut w).expect("encode leaf");
            }
            _ => w.write_u8(0),
        }
        RustCryptoProvider::hash(cs, w.as_slice())
    } else {
        let left_hash = raw_subtree_hash(cs, nodes, n_leaves, tree_math::left(x).expect("left"));
        let right_hash = raw_subtree_hash(
            cs,
            nodes,
            n_leaves,
            tree_math::right(x, n_leaves).expect("right"),
        );
        let mut w = Writer::new();
        w.write_u8(2);
        match nodes.get(x as usize).and_then(|o| o.as_ref()) {
            Some(Node::Parent(p)) => {
                w.write_u8(1);
                p.encode(&mut w).expect("encode parent");
            }
            _ => w.write_u8(0),
        }
        w.write_opaque(&left_hash).expect("left hash");
        w.write_opaque(&right_hash).expect("right hash");
        RustCryptoProvider::hash(cs, w.as_slice())
    }
}

fn raw_tree_hash(cs: CipherSuite, nodes: &[Option<Node>]) -> Vec<u8> {
    let n_leaves = ((nodes.len() as u32) / 2 + 1).next_power_of_two();
    let root = tree_math::root(n_leaves).expect("root");
    raw_subtree_hash(cs, nodes, n_leaves, root)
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
    rt_ext.extension_data = mutated_wire;

    if recompute_tree_hash {
        gi.group_context.tree_hash = raw_tree_hash(cs, &nodes);
    }

    let mut rng = NegRng(0x5160);
    let tbs = gi.encode_tbs().expect("gi tbs");
    gi.signature =
        sign_with_label::<RustCryptoProvider>(cs, sig_seed, b"GroupInfoTBS", &tbs, &mut rng)
            .expect("sign gi");

    MlsMessage {
        version: ProtocolVersion::Mls10,
        body: MlsMessageBody::GroupInfo(gi),
    }
    .to_bytes()
    .expect("encode gi")
}

/// Replace the 1-byte TLS varint at `offset` (value < 64) with a non-minimal 2-byte encoding.
fn make_non_minimal_varint_at(bytes: &[u8], offset: usize) -> Vec<u8> {
    let len = bytes[offset];
    assert!(
        len < 64,
        "expected 1-byte varint at offset {offset}, got {len:#x}"
    );
    let mut out = Vec::with_capacity(bytes.len() + 1);
    out.extend_from_slice(&bytes[..offset]);
    out.push(0x40);
    out.push(len);
    out.extend_from_slice(&bytes[offset + 1..]);
    out
}

/// Seal any validly-signed `AuthenticatedContent` into a `PrivateMessage` with caller-chosen
/// trailing `padding` bytes (use `&[]` for the positive control, nonzero bytes for RFC 9420 §6.3.1).
fn seal_private_message_with_padding(
    fix: &LiveFixture,
    auth: &AuthenticatedContent,
    padding: &[u8],
    seed: u64,
) -> Vec<u8> {
    let mut rng = NegRng(seed);
    let ct = auth.content.content_type();
    let (generation, gk, _plan) = fix
        .snap
        .secret_tree
        .peek_send_key::<RustCryptoProvider>(fix.snap.own_leaf, ct)
        .expect("peek send key");
    let mut reuse_guard = [0u8; 4];
    rng.fill_bytes(&mut reuse_guard);
    let nonce = apply_reuse_guard(gk.nonce.as_array(), &reuse_guard);

    let mut pt = Writer::new();
    auth.content.body.encode_body(&mut pt).expect("body");
    auth.auth.encode_for(ct, &mut pt).expect("auth");
    pt.write_bytes(padding);

    let mut content_aad = Writer::new();
    content_aad
        .write_opaque(&fix.snap.group_context.group_id)
        .unwrap();
    content_aad.write_u64(fix.snap.group_context.epoch);
    ct.encode(&mut content_aad).unwrap();
    content_aad
        .write_opaque(&auth.content.authenticated_data)
        .unwrap();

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
    ct.encode(&mut sd_aad).unwrap();

    let sd = SenderData {
        leaf_index: fix.snap.own_leaf,
        generation,
        reuse_guard,
    };
    let encrypted_sender_data = RustCryptoProvider::aead_seal(
        fix.cs,
        sd_key.as_slice(),
        sd_nonce.as_slice(),
        sd_aad.as_slice(),
        &sd.to_bytes().unwrap(),
    )
    .expect("seal sd");

    MlsMessage {
        version: ProtocolVersion::Mls10,
        body: MlsMessageBody::PrivateMessage(Box::new(PrivateMessage {
            group_id: fix.snap.group_context.group_id.clone(),
            epoch: fix.snap.group_context.epoch,
            content_type: ct,
            authenticated_data: auth.content.authenticated_data.clone(),
            encrypted_sender_data,
            ciphertext,
        })),
    }
    .to_bytes()
    .expect("encode priv")
}

fn build_signed_private_app_auth(fix: &LiveFixture, seed: u64) -> AuthenticatedContent {
    let mut rng = NegRng(seed);
    let content = FramedContent {
        group_id: fix.snap.group_context.group_id.clone(),
        epoch: fix.snap.group_context.epoch,
        sender: Sender::Member(fix.snap.own_leaf),
        authenticated_data: Vec::new(),
        body: FramedContentBody::Application(b"hello-private-app".to_vec()),
    };
    sign_framed_content::<RustCryptoProvider>(
        fix.cs,
        WireFormat::PrivateMessage,
        content,
        Some(&fix.snap.group_context),
        None,
        &fix.committer.sig_seed,
        &mut rng,
    )
    .expect("sign app")
}

/// Extract the genuine `AuthenticatedContent` (with authentic `WireFormat::PrivateMessage`
/// signature and confirmation_tag) from `fix.valid_priv_commit_wire` using a peer's view.
fn extract_authentic_priv_commit_auth(fix: &LiveFixture) -> AuthenticatedContent {
    let MlsMessage {
        body: MlsMessageBody::PrivateMessage(pm),
        ..
    } = MlsMessage::from_bytes(&fix.valid_priv_commit_wire).unwrap()
    else {
        panic!("valid_priv_commit_wire not PrivateMessage");
    };
    // Unprotect with `own_leaf = 1` (a non-sender peer) so `unprotect_private_message_peek_fast`
    // accepts leaf 0's handshake ratchet cleanly without burning anything.
    let gc_bytes = fix.snap.group_context.to_bytes().unwrap();
    let unprotected = unprotect_private_message_peek_fast::<RustCryptoProvider>(
        fix.cs,
        &pm,
        &fix.snap.group_context.group_id,
        fix.snap.group_context.epoch,
        Some(&gc_bytes),
        Some(&fix.snap.group_context),
        |leaf| fix.snap.tree.leaf(leaf).map(|l| l.signature_key.as_slice()),
        &fix.snap.secret_tree,
        fix.snap.epoch_secrets.sender_data_secret.as_slice(),
        Some(1),
    )
    .expect("unprotect baseline private commit");
    unprotected.auth_content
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
            extensions: vec![
                Extension::APP_DATA_DICTIONARY,
                Extension::LAST_RESORT_LEGACY,
                0xff01,
            ],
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

struct WelcomeFixture {
    cs: CipherSuite,
    sig_seed: [u8; 32],
    gc: GroupContext,
    tree: RatchetTree,
    added_members: Vec<(u32, KeyPackage)>,
    valid_welcome: Vec<u8>,
    invitees: Vec<Box<dyn InteropPeer>>,
}

impl WelcomeFixture {
    fn build(suite: u16, seed_salt: u64) -> Self {
        let cs = CipherSuite::from_u16(suite).expect("suite");
        let kinds = target_kinds(suite);
        let mut creator = RmlsPeer::<RustCryptoProvider>::new(
            ImplKind::RmlsRustCrypto,
            suite,
            b"wel-creator",
            40_000 + seed_salt,
        );
        creator.create_group(&format!("wel-{suite:04x}-{seed_salt}").into_bytes());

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

        let mut invitees: Vec<Box<dyn InteropPeer>> = Vec::with_capacity(kinds.len());
        let mut add_props: Vec<Proposal> = Vec::with_capacity(kinds.len());
        let mut added_members: Vec<(u32, KeyPackage)> = Vec::with_capacity(kinds.len());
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
            added_members.push((2 + i as u32, *kp));
            invitees.push(peer);
        }

        let mut rng = NegRng(43_000 + seed_salt);
        let g = creator.group.as_mut().unwrap();
        let st = g
            .create_commit(add_props, false, vec![], false, None, &|_| None, &mut rng)
            .expect("welcome batch commit");
        let valid_welcome = st.welcome.clone().expect("welcome");
        g.merge_staged_commit(st).unwrap();

        Self {
            cs,
            sig_seed: creator.sig_seed,
            gc: g.group_context().clone(),
            tree: g.tree().clone(),
            added_members,
            valid_welcome,
            invitees,
        }
    }
}

fn test_welcome_mutation(
    suite: u16,
    name: &'static str,
    seed_salt: u64,
    expected_rmls_err: &str,
    peer_check: PeerErrCheck,
    policy: ParityPolicy,
    mutate_welcome_wire: impl FnOnce(&WelcomeFixture) -> Vec<u8>,
) {
    let mut wf = WelcomeFixture::build(suite, seed_salt);
    let mutated = mutate_welcome_wire(&wf);
    let mut results = Vec::with_capacity(wf.invitees.len());
    for inv in &mut wf.invitees {
        results.push((inv.kind(), inv.try_join_welcome(&mutated)));
    }
    verify_outcome(
        &NegOutcome {
            name,
            suite,
            results,
        },
        expected_rmls_err,
        peer_check,
        policy,
    );
}

/// Re-encrypt a (possibly mutated) `GroupInfo` into a cryptographically valid `Welcome`.
fn build_reencrypted_welcome(
    wf: &WelcomeFixture,
    mutate_gi: impl FnOnce(&mut GroupInfo),
) -> Vec<u8> {
    let mut rng = NegRng(0x5EED_CAFE);
    let mut init_secret = vec![0u8; wf.cs.hash_len()];
    let mut commit_secret = vec![0u8; wf.cs.hash_len()];
    let zero_psk = vec![0u8; wf.cs.hash_len()];
    rng.fill_bytes(&mut init_secret);
    rng.fill_bytes(&mut commit_secret);

    let mut gi = GroupInfo {
        group_context: wf.gc.clone(),
        extensions: vec![Extension {
            extension_type: Extension::RATCHET_TREE,
            extension_data: wf.tree.encode_wire().unwrap(),
        }],
        confirmation_tag: vec![0u8; wf.cs.hash_len()],
        signer: 0,
        signature: Vec::new(),
    };
    mutate_gi(&mut gi);

    let gc_bytes = gi.group_context.to_bytes().unwrap();
    let epoch_secrets = EpochSecrets::derive::<RustCryptoProvider>(
        wf.cs,
        &init_secret,
        &commit_secret,
        &zero_psk,
        &gc_bytes,
    )
    .unwrap();
    gi.confirmation_tag = rmls::key_schedule::compute_confirmation_tag::<RustCryptoProvider>(
        wf.cs,
        epoch_secrets.confirmation_key.as_slice(),
        &gi.group_context.confirmed_transcript_hash,
    )
    .unwrap();
    let tbs = gi.encode_tbs().unwrap();
    gi.signature = sign_with_label::<RustCryptoProvider>(
        wf.cs,
        &wf.sig_seed,
        b"GroupInfoTBS",
        &tbs,
        &mut rng,
    )
    .unwrap();

    let welcome = make_welcome::<RustCryptoProvider>(
        wf.cs,
        &gi,
        &epoch_secrets,
        &wf.added_members,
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
    // 0. Positive Controls: prove EVERY baseline artifact AND EVERY hand-built
    //    builder (with no-op mutation / zero padding) is ACCEPTED by all stacks!
    // =========================================================================
    {
        // 0a. Baseline App + Public Commit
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

        // 0b. Hand-built PrivateMessage App (zero padding)
        let mut fix_papp = LiveFixture::build(suite, next_salt());
        let auth_app = build_signed_private_app_auth(&fix_papp, 0x0A01);
        let zero_pad_app = seal_private_message_with_padding(&fix_papp, &auth_app, &[], 0x0A02);
        for t in &mut fix_papp.targets {
            assert!(
                t.try_process_message(&zero_pad_app).is_ok(),
                "positive control hand-built zero-pad PrivateMessage App failed on {} (suite {suite:#06x})",
                t.kind().name()
            );
        }

        // 0c. Hand-built PrivateMessage Commit (zero padding)
        let mut fix_pcom = LiveFixture::build(suite, next_salt());
        let auth_com = extract_authentic_priv_commit_auth(&fix_pcom);
        let zero_pad_com = seal_private_message_with_padding(&fix_pcom, &auth_com, &[], 0x0A03);
        for t in &mut fix_pcom.targets {
            assert!(
                t.try_process_message(&zero_pad_com).is_ok(),
                "positive control hand-built zero-pad PrivateMessage Commit failed on {} (suite {suite:#06x})",
                t.kind().name()
            );
        }

        // 0d. Baseline GroupInfo + ExternalJoin on fresh outsiders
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

        // 0e. Hand-built KeyPackage (no-op mutation)
        let mut fix_kp = LiveFixture::build(suite, next_salt());
        let noop_kp = build_mutated_key_package(cs, 91_500, |_| {});
        for t in &mut fix_kp.targets {
            assert!(
                t.try_commit_add(&noop_kp).is_ok(),
                "positive control build_mutated_key_package(noop) failed on {} (suite {suite:#06x})",
                t.kind().name()
            );
        }

        // 0f. Hand-built Welcome (build_reencrypted_welcome with no-op mutation)
        let mut wf = WelcomeFixture::build(suite, next_salt());
        let noop_welcome = build_reencrypted_welcome(&wf, |_| {});
        for inv in &mut wf.invitees {
            assert!(
                inv.try_join_welcome(&noop_welcome).is_ok(),
                "positive control build_reencrypted_welcome(noop) failed on {} (suite {suite:#06x})",
                inv.kind().name()
            );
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
            "TrailingData",
            peer_err("TrailingData", "UnexpectedTrailingData"),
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
            "TrailingData",
            peer_err("TrailingData", "UnexpectedTrailingData"),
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
            "TrailingData",
            peer_err("TrailingData", "UnexpectedTrailingData"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 4. Trailing garbage on GroupInfo
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut wire = fix.valid_group_info_wire.clone();
        wire.push(0x55);
        // Note: `join_by_external_commit_with_options` tries `MlsMessage` decode first (which
        // returns `TrailingData`), then falls back to bare `GroupInfo` decode where the leading
        // `MlsMessage` version+wire_format bytes (0x0001, 0x0004) are parsed as `cipher_suite=4`.
        verify_outcome(
            &fix.eval_on_targets("wire_trailing_garbage_group_info", TargetOp::ExternalJoin, &wire),
            "UnsupportedCipherSuite(4)",
            peer_err("TrailingData", "UnexpectedTrailingData"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 5. Trailing garbage on Welcome
    test_welcome_mutation(
        suite,
        "wire_trailing_garbage_welcome",
        next_salt(),
        "TrailingData",
        peer_err("TrailingData", "UnexpectedTrailingData"),
        ParityPolicy::AllReject,
        |wf| {
            let mut w = wf.valid_welcome.clone();
            w.push(0xAA);
            w
        },
    );
    count += 1;

    // 6. Non-minimal TLS varint on PublicMessage Commit group_id (RFC 9420 §2.1.2)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = make_non_minimal_varint_at(&fix.valid_commit_wire, 4);
        verify_outcome(
            &fix.eval_on_targets("wire_non_minimal_varint_commit", TargetOp::ProcessMessage, &wire),
            "NonMinimalVarint",
            peer_err("InvalidVectorLength", "VarIntMinimumLengthEncoding"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 7. Non-minimal TLS varint on KeyPackage init_key
    {
        let fix = LiveFixture::build(suite, next_salt());
        let raw = &fix.valid_kp_wire;
        let wire = if raw[8] < 64 {
            make_non_minimal_varint_at(raw, 8)
        } else {
            let len = (((raw[8] & 0x3f) as u32) << 8) | (raw[9] as u32);
            let mut out = Vec::with_capacity(raw.len() + 2);
            out.extend_from_slice(&raw[..8]);
            out.extend_from_slice(&(0x8000_0000u32 | len).to_be_bytes());
            out.extend_from_slice(&raw[10..]);
            out
        };
        verify_outcome(
            &fix.eval_on_targets("wire_non_minimal_varint_kp", TargetOp::CommitAdd, &wire),
            "NonMinimalVarint",
            peer_err("InvalidVectorLength", "VarIntMinimumLengthEncoding"),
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
            "UnexpectedEof",
            peer_err("EndOfStream", "UnexpectedEOF"),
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
            "UnsupportedProtocolVersion(2)",
            peer_err("protocol version is not 1.0", "ProtocolVersionMismatch"),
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
            "TrailingData",
            peer_err("TrailingData", "UnexpectedTrailingData"),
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
            "UnsupportedWireFormat(153)",
            peer_err("UnknownValue(153)", "UnsupportedEnumDiscriminant"),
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
                path: Some(fix.baseline_update_path()),
            })),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("msg_wrong_epoch_future", TargetOp::ProcessMessage, &wire),
            "InvalidEpoch",
            peer_err("WrongEpoch", "InvalidEpoch"),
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
            "InvalidEpoch",
            peer_err("WrongEpoch", "InvalidEpoch"),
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
                path: Some(fix.baseline_update_path()),
            })),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("msg_wrong_group_id", TargetOp::ProcessMessage, &wire),
            "GroupIdMismatch",
            peer_err("WrongGroupId", "GroupIdMismatch"),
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
            "InvalidSignature",
            peer_err("InvalidSignature", "InvalidSignature"),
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
            "InvalidMac",
            peer_err("InvalidMembershipTag", "InvalidMembershipTag"),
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
            "InvalidMac",
            peer_err("ConfirmationTagMismatch", "InvalidConfirmationTag"),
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
            "InvalidProposal",
            peer_err("UnencryptedApplicationMessage", "UnencryptedApplicationMessage"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 19. PrivateMessage Application with NONZERO padding bytes (RFC 9420 §6.3.1!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let auth = build_signed_private_app_auth(&fix, 0xBAD0_9AD0 ^ u64::from(suite));
        let wire = seal_private_message_with_padding(&fix, &auth, &[0x00, 0x00, 0x01, 0x00], 19);
        verify_outcome(
            &fix.eval_on_targets("priv_nonzero_padding_app", TargetOp::ProcessMessage, &wire),
            "NonzeroPadding",
            peer_err("MalformedContent", "SerializationError"),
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
            "DecryptionFailed",
            peer_err("AeadError", "AeadError"),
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
            "DecryptionFailed",
            peer_err("AeadError", "AeadError"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 22. PrivateMessage replay (same valid ciphertext delivered twice!)
    {
        let mut fix = LiveFixture::build(suite, next_salt());
        let wire = fix.valid_app_wire.clone();
        for t in &mut fix.targets {
            assert_eq!(t.decrypt_app(&wire), b"baseline-app-payload");
        }
        verify_outcome(
            &fix.eval_on_targets("priv_app_replay", TargetOp::ProcessMessage, &wire),
            "GenerationAlreadyConsumed",
            peer_err("SecretReuseError", "KeyMissing"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // =========================================================================
    // C. RFC 9420 §12 Commit & Proposal Semantic Mutations (11 cases)
    //    (Validly signed, validly membership-MACed, with matched UpdatePaths AND
    //    peer-side error category assertions proving ALL stacks hit the semantic check!)
    // =========================================================================

    // 23. Duplicate Remove proposals for the same leaf in one Commit (1 pending ref + 1 inline,
    //     using an UpdatePath from a genuine Remove(1) Commit so path length matches!)
    {
        let mut fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(23);
        // Generate an UpdatePath whose filtered direct path matches removing leaf 1
        let mut rem_clone = fix.committer.group.as_ref().unwrap().clone();
        let st_rem = rem_clone
            .create_commit(
                vec![Proposal::Remove(1)],
                false,
                vec![],
                false,
                None,
                &|_| None,
                &mut rng,
            )
            .unwrap();
        let MlsMessage {
            body: MlsMessageBody::PublicMessage(rem_pm),
            ..
        } = MlsMessage::from_bytes(st_rem.commit_message.as_ref().unwrap()).unwrap()
        else {
            panic!("pm");
        };
        let FramedContentBody::Commit(rem_c) = rem_pm.content.body else {
            panic!("commit");
        };
        let rem_path = rem_c.path.expect("Remove commit carries UpdatePath");

        // Send a genuine pending Remove(1) proposal so the two Remove(1)s have distinct refs
        // (preventing ProposalQueue deduplication by hash!)
        let (rem_prop_wire, rem_prop_ref) = fix
            .committer
            .group
            .as_mut()
            .unwrap()
            .send_proposal(Proposal::Remove(1), vec![], false, &mut rng)
            .unwrap();
        for t in &mut fix.targets {
            t.process_proposal(&rem_prop_wire);
        }

        let commit = Commit {
            proposals: vec![
                ProposalOrRef::Reference(rem_prop_ref),
                ProposalOrRef::Proposal(Box::new(Proposal::Remove(1))),
            ],
            path: Some(rem_path),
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
            "ConflictingProposals",
            peer_err("DuplicateMemberRemoval", "RemovingNonExistingMember"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 24. Duplicate Add proposals sharing the same signature_key (distinct init_keys so
    //     OpenMLS cannot deduplicate by ProposalRef hash!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(24);
        let mut sig_seed = [0u8; 32];
        rng.fill_bytes(&mut sig_seed);
        let make_kp = |rng: &mut NegRng| -> Box<KeyPackage> {
            let mut init_ikm = [0u8; 32];
            let mut leaf_ikm = [0u8; 32];
            rng.fill_bytes(&mut init_ikm);
            rng.fill_bytes(&mut leaf_ikm);
            let (_, init_pk) = hpke::derive_key_pair::<RustCryptoProvider>(cs, &init_ikm).unwrap();
            let (_, leaf_pk) = hpke::derive_key_pair::<RustCryptoProvider>(cs, &leaf_ikm).unwrap();
            let sig_pk = RustCryptoProvider::sig_public_key(cs, &sig_seed);
            let now = now_secs();
            let mut leaf = LeafNode {
                encryption_key: leaf_pk,
                signature_key: sig_pk,
                credential: Credential::Basic(b"dup-add-member".to_vec()),
                capabilities: Capabilities {
                    versions: vec![ProtocolVersion::Mls10 as u16],
                    cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
                    extensions: vec![
                        Extension::APP_DATA_DICTIONARY,
                        Extension::LAST_RESORT_LEGACY,
                        0xff01,
                    ],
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
                &sig_seed,
                b"LeafNodeTBS",
                &ltbs,
                rng,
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
                &sig_seed,
                b"KeyPackageTBS",
                &ktbs,
                rng,
            )
            .unwrap();
            Box::new(kp)
        };
        let kp1 = make_kp(&mut rng);
        let kp2 = make_kp(&mut rng);
        let commit = Commit {
            proposals: vec![
                ProposalOrRef::Proposal(Box::new(Proposal::Add(kp1))),
                ProposalOrRef::Proposal(Box::new(Proposal::Add(kp2))),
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
            "DuplicateKeyInTree",
            peer_err("DuplicateSignatureKey", "DuplicateLeafData"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 25. Update + Remove conflict targeting the same leaf in one Commit (RFC 9420 §12.2)
    {
        let mut fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(25);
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

        let mac_key = [0x42u8; 32];
        let snap_bytes = fix.committer.group.as_ref().unwrap().snapshot(&mac_key).unwrap();
        fix.snap =
            decode_snapshot::<RustCryptoProvider>(snap_bytes.as_slice(), &mac_key, None, 0).unwrap();

        let mut cloned = fix.committer.group.as_ref().unwrap().clone();
        let st_base = cloned
            .create_commit(vec![], false, vec![], false, None, &|_| None, &mut rng)
            .unwrap();
        fix.valid_commit_wire = st_base.commit_message.unwrap();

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
            path: Some(fix.baseline_update_path()),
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
            "ConflictingProposals",
            peer_err("DuplicateMemberRemoval", "UpdatingNonExistingMember"),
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
            path: Some(fix.baseline_update_path()),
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
            "ConflictingProposals",
            peer_err("AttemptedSelfRemoval", "CommitterSelfRemoval"),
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
                path: Some(fix.baseline_update_path()),
            })),
        };
        let wire = fix.sign_and_mac_public_msg(content, Some(vec![0u8; cs.hash_len()]), &mut rng);
        verify_outcome(
            &fix.eval_on_targets("commit_invalid_sender_leaf_oob", TargetOp::ProcessMessage, &wire),
            "InvalidSender",
            peer_err("UnknownMember", "InvalidNodeIndex"),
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
            "MissingUpdatePath",
            peer_err("RequiredPathNotFound", "CommitMissingPath"),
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
        let wire = fix.sign_and_mac_public_msg(pm.content, pm.auth.confirmation_tag, &mut rng);
        verify_outcome(
            &fix.eval_on_targets(
                "commit_tampered_update_path_parent_hash",
                TargetOp::ProcessMessage,
                &wire,
            ),
            "InvalidParentHash",
            peer_err("ParentHashMismatch", "ParentHashMismatch"),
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
            path: Some(fix.baseline_update_path()),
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
            "ExternalCommitError",
            peer_err("ExternalInitProposalInRegularCommit", "InvalidProposalTypeForSender"),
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
            path: Some(fix.baseline_update_path()),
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
            "ConflictingProposals",
            peer_err("ReInitProposalNotAlone", "OtherProposalWithReInit"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 32. Standalone Remove(99) proposal targeting out-of-bounds leaf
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
            "InvalidProposal",
            ANY_PEER_ERR,
            ParityPolicy::RmlsStricter {
                openmls_accepts: true,
                mlsrs_accepts: true,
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
            &fix.eval_on_targets(
                "proposal_update_wrong_leaf_source",
                TargetOp::ProcessMessage,
                &wire,
            ),
            "InvalidLeafNode",
            PeerErrCheck {
                openmls_contains: Some("InvalidLeafNodeSourceType"),
                mlsrs_contains: None,
            },
            ParityPolicy::RmlsStricter {
                openmls_accepts: false,
                mlsrs_accepts: true,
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
            c.proposals.clear();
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
            &fix.eval_on_targets(
                "ext_commit_missing_external_init",
                TargetOp::ProcessMessage,
                &wire,
            ),
            "ExternalCommitError",
            peer_err("NoExternalInitProposals", "ExternalCommitMustHaveExactlyOneExternalInit"),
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
            c.path = None;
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
            "MissingUpdatePath",
            peer_err("NoPath", "CommitMissingPath"),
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
            "InvalidTreeHash",
            peer_err("TreeHashMismatch", "TreeHashMismatch"),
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
            "InvalidParentHash",
            peer_err("InvalidParentHash", "ParentHashMismatch"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 38. GroupInfo with tampered unmerged_leaves in RatchetTree (recomputed tree_hash + valid sig!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = mutate_tree_in_group_info(
            cs,
            &fix.valid_group_info_wire,
            &fix.committer.sig_seed,
            true,
            |nodes| {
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
            &fix.eval_on_targets(
                "group_info_tampered_unmerged_leaves",
                TargetOp::ExternalJoin,
                &wire,
            ),
            "InvalidUnmergedLeaves",
            peer_err("UnmergedLeafNotADescendant", "ParentHashMismatch"),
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
            "ExternalCommitError",
            peer_err("MissingExternalPub", "MissingExternalPubExtension"),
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
            "CipherSuiteMismatch",
            peer_err("InvalidAddProposalCiphersuiteOrVersion", "CipherSuiteMismatch"),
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
            "InvalidLeafNode",
            PeerErrCheck {
                openmls_contains: Some("CiphersuiteNotInCapabilities"),
                mlsrs_contains: None,
            },
            ParityPolicy::RmlsStricter {
                openmls_accepts: false,
                mlsrs_accepts: true,
                reason: "RFC 9420 §7.2/§12.1.1: rmls and OpenMLS enforce leaf_node.capabilities.cipher_suites contains group suite; mls-rs 0.58 does not enforce this on add_member",
            },
        );
        count += 1;
    }

    // 42. KeyPackage expired lifetime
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
            "ExpiredLifetime",
            peer_err("Expired", "InvalidLifetime"),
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
            "ExpiredLifetime",
            peer_err("NotValidYet", "InvalidLifetime"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 44. KeyPackage init_key == leaf_node.encryption_key (RFC 9420 §10.1!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let wire = build_mutated_key_package(cs, 70_044, |kp| {
            kp.init_key = kp.leaf_node.encryption_key.clone();
        });
        verify_outcome(
            &fix.eval_on_targets("kp_init_key_equals_enc_key", TargetOp::CommitAdd, &wire),
            "InvalidKeyPackage",
            peer_err("InitKeyEqualsEncryptionKey", "InitLeafKeyEquality"),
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
            "InvalidKeyPackage",
            peer_err("InvalidLeafNodeSourceType", "InvalidLeafNodeSource"),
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
            "InvalidSignature",
            peer_err("InvalidSignature", "InvalidSignature"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 47. Welcome mismatched cipher suite
    test_welcome_mutation(
        suite,
        "welcome_mismatched_cipher_suite",
        next_salt(),
        "CipherSuiteMismatch",
        peer_err("CiphersuiteMismatch", "CipherSuiteMismatch"),
        ParityPolicy::AllReject,
        |wf| {
            let MlsMessage {
                body: MlsMessageBody::Welcome(mut wel),
                ..
            } = MlsMessage::from_bytes(&wf.valid_welcome).unwrap()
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
        "DecryptionFailed",
        peer_err("DecryptionFailed", "AeadError"),
        ParityPolicy::AllReject,
        |wf| {
            let MlsMessage {
                body: MlsMessageBody::Welcome(mut wel),
                ..
            } = MlsMessage::from_bytes(&wf.valid_welcome).unwrap()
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
        "DecryptionFailed",
        peer_err("DecryptionFailed", "AeadError"),
        ParityPolicy::AllReject,
        |wf| {
            let MlsMessage {
                body: MlsMessageBody::Welcome(mut wel),
                ..
            } = MlsMessage::from_bytes(&wf.valid_welcome).unwrap()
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
        "InvalidTreeHash",
        peer_err("TreeHashMismatch", "TreeHashMismatch"),
        ParityPolicy::AllReject,
        |wf| {
            build_reencrypted_welcome(wf, |gi| {
                gi.group_context.tree_hash[0] ^= 0xFF;
            })
        },
    );
    count += 1;

    // 51. Welcome with validly HPKE-encrypted & signed GroupInfo carrying a BAD parent_hash
    //     in RatchetTree (with tree_hash RECOMPUTED so parent-hash check MUST catch it!)
    test_welcome_mutation(
        suite,
        "welcome_bad_parent_hash",
        next_salt(),
        "InvalidParentHash",
        peer_err("InvalidParentHash", "ParentHashMismatch"),
        ParityPolicy::AllReject,
        |wf| {
            build_reencrypted_welcome(wf, |gi| {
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
                    p.parent_hash = vec![0xDE; wf.cs.hash_len()];
                } else {
                    p.parent_hash[0] ^= 0xFF;
                }
                let mutated_wire = encode_tree_nodes(&nodes);
                rt_ext.extension_data = mutated_wire.clone();
                let mut mt = RatchetTree::decode_wire(&mutated_wire).unwrap();
                gi.group_context.tree_hash = mt
                    .compute_and_cache_tree_hash::<RustCryptoProvider>(wf.cs)
                    .unwrap();
            })
        },
    );
    count += 1;

    // =========================================================================
    // F. Additional Adversarial RFC 9420 Semantic Cases (12 cases -> 63 total)
    // =========================================================================

    // 52. Inline Remove(99) inside a Commit WITH real UpdatePath (ALL stacks MUST reject on OOB Remove!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let mut rng = NegRng(52);
        let commit = Commit {
            proposals: vec![ProposalOrRef::Proposal(Box::new(Proposal::Remove(99)))],
            path: Some(fix.baseline_update_path()),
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
            "NodeOutOfBounds",
            peer_err("UnknownMemberRemoval", "InvalidNodeIndex"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 53. Commit adding KeyPackage reusing an existing member's signature_key (RFC 9420 §7.3!)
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
                extensions: vec![
                    Extension::APP_DATA_DICTIONARY,
                    Extension::LAST_RESORT_LEGACY,
                    0xff01,
                ],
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
            "DuplicateKeyInTree",
            peer_err("DuplicateSignatureKey", "DuplicateLeafData"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 54. Commit adding KeyPackage reusing an existing member's encryption_key (RFC 9420 §7.3!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let existing_enc_key = fix.snap.tree.leaf(0).unwrap().encryption_key.clone();
        let kp_wire = build_mutated_key_package(cs, 70_054, |kp| {
            kp.leaf_node.encryption_key = existing_enc_key;
        });
        verify_outcome(
            &fix.eval_on_targets("kp_duplicate_enc_key_in_tree", TargetOp::CommitAdd, &kp_wire),
            "DuplicateKeyInTree",
            peer_err("DuplicateEncryptionKey", "DuplicateLeafData"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 55. Commit with GroupContextExtensions introducing an unsupported extension (WITH UpdatePath!)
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
            path: Some(fix.baseline_update_path()),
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
            "UnsupportedExtension(65518)",
            peer_err("ExtensionNotInRequiredCapabilities", "UnsupportedGroupExtension"),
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
            path: Some(fix.baseline_update_path()),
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
            "InvalidProposal",
            peer_err("MissingProposal", "ProposalNotFound"),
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
            "DuplicateExtension",
            peer_err("duplicate extensions", "SerializationError"),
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
            "InvalidExtension",
            peer_err("RatchetTree that is not allowed in leaf nodes", "ExtensionNotInCapabilities"),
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
            "ExpiredLifetime",
            peer_err("NotValidYet", "InvalidLifetime"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 60. ExternalCommit with duplicate ExternalInit proposals (distinct KEM outputs so
    //     OpenMLS cannot deduplicate by ProposalRef hash!)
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
            let mut second = c.proposals[0].clone();
            if let ProposalOrRef::Proposal(ref mut prop) = second
                && let Proposal::ExternalInit(ref mut kem) = **prop
            {
                kem[0] ^= 0xFF;
            }
            c.proposals.push(second);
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
            &fix.eval_on_targets(
                "ext_commit_duplicate_external_init",
                TargetOp::ProcessMessage,
                &wire,
            ),
            "ExternalCommitError",
            peer_err("MultipleExternalInitProposals", "ExternalCommitMustHaveExactlyOneExternalInit"),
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
            "InvalidSignature",
            peer_err("InvalidGroupInfoSignature", "InvalidSignature"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    // 62. Welcome with validly HPKE-encrypted & validly signed GroupInfo carrying a BAD confirmation_tag!
    test_welcome_mutation(
        suite,
        "welcome_bad_confirmation_tag",
        next_salt(),
        "InvalidMac",
        peer_err("ConfirmationTagMismatch", "InvalidConfirmationTag"),
        ParityPolicy::AllReject,
        |wf| {
            let mut rng = NegRng(0xBAD_7A6);
            let mut init_secret = vec![0u8; wf.cs.hash_len()];
            let mut commit_secret = vec![0u8; wf.cs.hash_len()];
            let zero_psk = vec![0u8; wf.cs.hash_len()];
            rng.fill_bytes(&mut init_secret);
            rng.fill_bytes(&mut commit_secret);
            let gc_bytes = wf.gc.to_bytes().unwrap();
            let epoch_secrets = EpochSecrets::derive::<RustCryptoProvider>(
                wf.cs,
                &init_secret,
                &commit_secret,
                &zero_psk,
                &gc_bytes,
            )
            .unwrap();
            let mut bad_tag = rmls::key_schedule::compute_confirmation_tag::<RustCryptoProvider>(
                wf.cs,
                epoch_secrets.confirmation_key.as_slice(),
                &wf.gc.confirmed_transcript_hash,
            )
            .unwrap();
            bad_tag[0] ^= 0xFF;
            let mut gi = GroupInfo {
                group_context: wf.gc.clone(),
                extensions: vec![Extension {
                    extension_type: Extension::RATCHET_TREE,
                    extension_data: wf.tree.encode_wire().unwrap(),
                }],
                confirmation_tag: bad_tag,
                signer: 0,
                signature: Vec::new(),
            };
            let tbs = gi.encode_tbs().unwrap();
            gi.signature = sign_with_label::<RustCryptoProvider>(
                wf.cs,
                &wf.sig_seed,
                b"GroupInfoTBS",
                &tbs,
                &mut rng,
            )
            .unwrap();
            let welcome = make_welcome::<RustCryptoProvider>(
                wf.cs,
                &gi,
                &epoch_secrets,
                &wf.added_members,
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
    //     Built from a genuine PrivateMessage Commit (whose zero-padding control passed in Section 0c!)
    {
        let fix = LiveFixture::build(suite, next_salt());
        let auth_com = extract_authentic_priv_commit_auth(&fix);
        let wire = seal_private_message_with_padding(&fix, &auth_com, &[0x00, 0x01], 63);
        verify_outcome(
            &fix.eval_on_targets("priv_nonzero_padding_commit", TargetOp::ProcessMessage, &wire),
            "NonzeroPadding",
            peer_err("MalformedContent", "SerializationError"),
            ParityPolicy::AllReject,
        );
        count += 1;
    }

    let impls = target_kinds(suite)
        .iter()
        .map(|k| k.name())
        .collect::<Vec<_>>()
        .join("+");
    println!("PASS negative differential suite={suite:#06x} cases={count} impls={impls}");
    count
}
