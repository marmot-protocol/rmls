//! 4-Way Differential Interoperability Suite:
//! `rmls (RustCrypto)` <-> `rmls (LibcruxPq)` <-> `OpenMLS` <-> `mls-rs` <-> `zmls`
//! across all 4 Marmot cipher suites (0x0001, 0x0003, 0x0010, 0x0020).

mod mlsrs_peer;
mod negative_diff;
mod openmls_peer;
mod peer;
mod rmls_peer;
#[cfg(has_zmls)]
mod zmls_peer;

use peer::{ImplKind, InteropPeer};
use rmls::crypto::{LibcruxPqProvider, RustCryptoProvider};
use rmls_peer::RmlsPeer;

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }
    fn peer_seed(&mut self) -> u64 {
        let mut z = self.next().wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn usize(&mut self, bound: usize) -> usize {
        (self.next() as usize) % bound
    }
}

fn spawn(kind: ImplKind, suite: u16, id: &[u8], seed: u64) -> Box<dyn InteropPeer> {
    match kind {
        ImplKind::RmlsRustCrypto => {
            Box::new(RmlsPeer::<RustCryptoProvider>::new(kind, suite, id, seed))
        }
        ImplKind::RmlsLibcruxPq => {
            Box::new(RmlsPeer::<LibcruxPqProvider>::new(kind, suite, id, seed))
        }
        ImplKind::OpenMls => Box::new(openmls_peer::OpenMlsPeer::new(suite, id)),
        ImplKind::MlsRs => mlsrs_peer::new_mlsrs_peer(suite, id),
        #[cfg(has_zmls)]
        ImplKind::Zmls => Box::new(zmls_peer::ZmlsPeer::new(suite, id, seed)),
        #[cfg(not(has_zmls))]
        ImplKind::Zmls => panic!("zmls bridge not enabled on this build"),
    }
}

fn available_kinds(suite: u16) -> Vec<ImplKind> {
    let mut kinds = vec![ImplKind::RmlsRustCrypto, ImplKind::OpenMls];
    if suite == 0x0001 || suite == 0x0003 {
        kinds.push(ImplKind::MlsRs);
    }
    #[cfg(has_zmls)]
    kinds.push(ImplKind::Zmls);
    kinds.push(ImplKind::RmlsLibcruxPq);
    kinds
}

fn draft11_kinds() -> Vec<ImplKind> {
    #[allow(unused_mut)]
    let mut kinds = vec![
        ImplKind::RmlsRustCrypto,
        ImplKind::OpenMls,
        ImplKind::RmlsLibcruxPq,
    ];
    #[cfg(has_zmls)]
    kinds.insert(2, ImplKind::Zmls);
    kinds
}

fn verify_convergence(peers: &mut [Box<dyn InteropPeer>], label: &str) {
    assert!(!peers.is_empty());
    let ref_state = peers[0].state();
    for p in peers.iter_mut().skip(1) {
        let st = p.state();
        assert_eq!(
            st,
            ref_state,
            "state divergence in {label}: {} vs {}",
            p.kind().name(),
            peers[0].kind().name()
        );
    }
    // Bidirectional application message roundtrip from every peer to every other peer
    let n = peers.len();
    for sender in 0..n {
        let msg = format!("msg-{label}-from-{sender}-{}", peers[sender].kind().name());
        let wire = peers[sender].encrypt_app(msg.as_bytes());
        for receiver in 0..n {
            if receiver == sender {
                continue;
            }
            let pt = peers[receiver].decrypt_app(&wire);
            assert_eq!(
                pt,
                msg.as_bytes(),
                "app decrypt mismatch in {label}: {} -> {}",
                peers[sender].kind().name(),
                peers[receiver].kind().name()
            );
        }
    }
}

fn scenario_mixed_5way_and_ghost_parent(suite: u16) {
    let kinds = available_kinds(suite);

    let mut peers: Vec<Box<dyn InteropPeer>> = Vec::new();
    let mut p0 = spawn(kinds[0], suite, b"peer-0", 100);
    p0.create_group(&format!("mixed-{suite:04x}").into_bytes());
    peers.push(p0);

    // Add all remaining peers one by one, rotating committer across implementations
    let mut committers_used = std::collections::BTreeSet::new();
    for (idx, &k) in kinds.iter().enumerate().skip(1) {
        let mut newcomer = spawn(k, suite, format!("peer-{idx}").as_bytes(), 100 + idx as u64);
        let kp = newcomer.create_key_package();
        let committer = (idx - 1) % peers.len();
        committers_used.insert(committer);
        let bundle = peers[committer].commit_add(&kp, false);
        for (pi, peer) in peers.iter_mut().enumerate() {
            if pi != committer {
                peer.process_commit(&bundle.commit_wire, false);
            }
        }
        newcomer.join_welcome(bundle.welcome_wire.as_ref().expect("welcome"));
        peers.push(newcomer);
        verify_convergence(&mut peers, &format!("suite-{suite:04x}-add-{idx}"));
    }
    if kinds.len() >= 3 {
        assert!(
            committers_used.len() >= 2,
            "mixed-group Add must rotate across at least 2 committers (used: {committers_used:?})"
        );
    }

    // Updates from each peer (both public and private)
    for c in 0..peers.len() {
        let priv_mode = matches!(
            peers[c].kind(),
            ImplKind::RmlsRustCrypto | ImplKind::RmlsLibcruxPq | ImplKind::Zmls
        ) && (c % 2 == 1);
        let bundle = peers[c].commit_update(priv_mode);
        for (pi, peer) in peers.iter_mut().enumerate() {
            if pi != c {
                peer.process_commit(&bundle.commit_wire, false);
            }
        }
        verify_convergence(&mut peers, &format!("suite-{suite:04x}-update-{c}"));
    }

    // Ghost-parent truncation test: remove highest-index peers until tree shrinks across power-of-two boundary
    while peers.len() > 2 {
        let victim_pos = peers.len() - 1;
        let victim_leaf = peers[victim_pos].own_leaf();
        let committer = 0;
        let bundle = peers[committer].commit_remove(victim_leaf, false);
        for (pi, peer) in peers.iter_mut().enumerate() {
            if pi != committer {
                peer.process_commit(&bundle.commit_wire, pi == victim_pos);
            }
        }
        peers.remove(victim_pos);
        verify_convergence(&mut peers, &format!("suite-{suite:04x}-ghost-rem-{victim_leaf}"));
    }

    println!(
        "PASS mixed-group + ghost-parent suite={suite:#06x} peers={}",
        kinds.iter().map(|k| k.name()).collect::<Vec<_>>().join("+")
    );
}

fn scenario_external_commit(suite: u16) {
    let exporters = available_kinds(suite);

    for (i, &creator_kind) in exporters.iter().enumerate() {
        let joiner_kind = exporters[(i + 1) % exporters.len()];
        let mut creator = spawn(creator_kind, suite, b"ext-creator", 500 + i as u64);
        creator.create_group(&format!("ext-{suite:04x}-{i}").into_bytes());
        let gi = creator.export_group_info();

        let mut joiner = spawn(joiner_kind, suite, b"ext-joiner", 600 + i as u64);
        let commit_wire = joiner.external_join(&gi);
        creator.process_commit(&commit_wire, false);

        let mut peers = vec![creator, joiner];
        verify_convergence(
            &mut peers,
            &format!("ext-{suite:04x}-{}-to-{}", creator_kind.name(), joiner_kind.name()),
        );
    }
    println!("PASS external-commit matrix suite={suite:#06x}");
}

fn scenario_self_remove(suite: u16) {
    let trio = draft11_kinds();
    for (rot, &leaver_kind) in trio.iter().enumerate() {
        let committer_kind = trio[(rot + 1) % trio.len()];
        let third_kind = trio[(rot + 2) % trio.len()];

        let mut a = spawn(committer_kind, suite, b"sr-committer", 700 + rot as u64);
        a.create_group(&format!("sr-{suite:04x}-{rot}").into_bytes());

        let mut b = spawn(leaver_kind, suite, b"sr-leaver", 720 + rot as u64);
        let b_kp = b.create_key_package();
        let cb1 = a.commit_add(&b_kp, false);
        b.join_welcome(cb1.welcome_wire.as_ref().unwrap());

        let mut c = spawn(third_kind, suite, b"sr-third", 740 + rot as u64);
        let c_kp = c.create_key_package();
        let cb2 = a.commit_add(&c_kp, false);
        b.process_commit(&cb2.commit_wire, false);
        c.join_welcome(cb2.welcome_wire.as_ref().unwrap());

        // Leaver sends SelfRemove
        let sr_wire = b.propose_self_remove();
        a.process_proposal(&sr_wire);
        c.process_proposal(&sr_wire);

        // Committer commits pending SelfRemove
        let cb3 = a.commit_pending(false);
        c.process_commit(&cb3.commit_wire, false);
        b.process_commit(&cb3.commit_wire, true);

        let mut survivors = vec![a, c];
        verify_convergence(
            &mut survivors,
            &format!(
                "self-remove-{suite:04x}-{}-by-{}",
                leaver_kind.name(),
                committer_kind.name()
            ),
        );
    }
    let trio_names = trio.iter().map(|k| k.name()).collect::<Vec<_>>().join("+");
    println!(
        "PASS SelfRemove {}-way matrix ({trio_names}) suite={suite:#06x}",
        trio.len()
    );
}

fn scenario_fork_convergence(suite: u16) {
    // Rotate winning committer & resyncing peer across available implementations!
    let pool = draft11_kinds();
    let roles: Vec<(ImplKind, ImplKind, ImplKind)> = (0..pool.len().min(3))
        .map(|i| (pool[i], pool[(i + 1) % pool.len()], pool[(i + 2) % pool.len()]))
        .collect();
    for (rot, &(k_a, k_b, k_c)) in roles.iter().enumerate() {
        let mut a = spawn(k_a, suite, b"fork-a", 801 + rot as u64 * 10);
        a.create_group(&format!("fork-{suite:04x}-{rot}").into_bytes());
        let mut b = spawn(k_b, suite, b"fork-b", 802 + rot as u64 * 10);
        let b_kp = b.create_key_package();
        let cb1 = a.commit_add(&b_kp, false);
        b.join_welcome(cb1.welcome_wire.as_ref().unwrap());

        let mut c = spawn(k_c, suite, b"fork-c", 803 + rot as u64 * 10);
        let c_kp = c.create_key_package();
        let cb2 = a.commit_add(&c_kp, false);
        b.process_commit(&cb2.commit_wire, false);
        c.join_welcome(cb2.welcome_wire.as_ref().unwrap());

        let win = a.commit_update(false);
        let stale_before_win = c.commit_update(false);
        b.process_commit(&win.commit_wire, false);
        a.try_process_commit_expect_err(&stale_before_win.commit_wire);
        b.try_process_commit_expect_err(&stale_before_win.commit_wire);

        let gi = a.export_group_info();
        let mut c_resync = spawn(k_c, suite, b"fork-c-resync", 804 + rot as u64 * 10);
        let ext = c_resync.external_join(&gi);
        a.process_commit(&ext, false);
        b.process_commit(&ext, false);

        let mut converged = vec![a, b, c_resync];
        verify_convergence(&mut converged, &format!("fork-resync-{suite:04x}-{rot}"));
    }
    println!("PASS fork divergence + rejection + resync convergence (rotated roles) suite={suite:#06x}");
}

fn scenario_update_proposal_and_gce(suite: u16) {
    // 1. rmls issues `propose_update` -> OpenMLS commits it -> rmls & zmls follow & converge!
    // 2. rmls commits GroupContextExtensions (requires UpdatePath per RFC 9420 §17.4) -> OpenMLS & zmls accept!
    use rand_core::TryRng;
    struct R(u64);
    impl TryRng for R {
        type Error = core::convert::Infallible;
        fn try_next_u32(&mut self) -> Result<u32, Self::Error> { Ok(self.try_next_u64()? as u32) }
        fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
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
    impl rand_core::TryCryptoRng for R {}
    let mut rng = R(0x7777 ^ u64::from(suite));

    let mut rmls_p = RmlsPeer::<RustCryptoProvider>::new(ImplKind::RmlsRustCrypto, suite, b"rmls-u", 910);
    rmls_p.create_group(&format!("upd-gce-{suite:04x}").into_bytes());
    let mut omls_p = spawn(ImplKind::OpenMls, suite, b"omls-u", 911);
    let omls_kp = omls_p.create_key_package();
    let cb1 = rmls_p.commit_add(&omls_kp, false);
    omls_p.join_welcome(cb1.welcome_wire.as_ref().unwrap());

    let third_kind = if cfg!(has_zmls) {
        ImplKind::Zmls
    } else {
        ImplKind::RmlsLibcruxPq
    };
    let mut zmls_p = spawn(third_kind, suite, b"zmls-u", 912);
    let zmls_kp = zmls_p.create_key_package();
    let cb2 = rmls_p.commit_add(&zmls_kp, false);
    omls_p.process_commit(&cb2.commit_wire, false);
    zmls_p.join_welcome(cb2.welcome_wire.as_ref().unwrap());

    // Step 1: rmls proposes Update -> OpenMLS & zmls queue it -> OpenMLS commits it
    let (upd_wire, _) = rmls_p
        .group
        .as_mut()
        .unwrap()
        .propose_update(None, None, None, vec![], false, &mut rng)
        .expect("rmls propose_update");
    omls_p.process_proposal(&upd_wire);
    zmls_p.process_proposal(&upd_wire);
    let cb3 = omls_p.commit_pending(false);
    rmls_p.process_commit(&cb3.commit_wire, false);
    zmls_p.process_commit(&cb3.commit_wire, false);

    // Verify rmls can still follow OpenMLS after its own Update was committed
    let cb4 = omls_p.commit_update(false);
    rmls_p.process_commit(&cb4.commit_wire, false);
    zmls_p.process_commit(&cb4.commit_wire, false);

    // Step 2: rmls commits GroupContextExtensions (MUST include UpdatePath for OpenMLS & zmls!)
    let st_gce = rmls_p
        .group
        .as_mut()
        .unwrap()
        .create_commit(
            vec![rmls::proposals::Proposal::GroupContextExtensions(vec![])],
            false,
            vec![],
            false,
            None,
            &|_| None,
            &mut rng,
        )
        .expect("rmls GCE commit");
    let gce_wire = st_gce.commit_message.clone().unwrap();
    rmls_p.group.as_mut().unwrap().merge_staged_commit(st_gce).unwrap();
    omls_p.process_commit(&gce_wire, false);
    zmls_p.process_commit(&gce_wire, false);

    let mut peers: Vec<Box<dyn InteropPeer>> = vec![Box::new(rmls_p), omls_p, zmls_p];
    verify_convergence(&mut peers, &format!("update-proposal-gce-{suite:04x}"));
    println!(
        "PASS propose_update + GCE UpdatePath interop (rmls-rc <-> OpenMLS <-> {}) suite={suite:#06x}",
        third_kind.name()
    );
}

fn scenario_reinit_cross_suite() {
    // ReInit from 0x0001 -> 0x0020 between rmls (RustCrypto) and rmls (LibcruxPq) + OpenMLS + zmls
    use rand_core::TryRng;
    struct R(u64);
    impl TryRng for R {
        type Error = core::convert::Infallible;
        fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
            Ok(self.try_next_u64()? as u32)
        }
        fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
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
    impl rand_core::TryCryptoRng for R {}

    let mut rng = R(909);
    let s1 = rmls::types::CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;
    let s2 = rmls::types::CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;
    let caps_all = rmls::types::Capabilities {
        versions: vec![1],
        cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
        extensions: vec![6, 10, 0xff01],
        proposals: vec![8, 9, 10],
        credentials: vec![1],
    };
    let lt = rmls::types::Lifetime {
        not_before: 1,
        not_after: 4_000_000_000,
    };

    let mut a = rmls::group::Group::<RustCryptoProvider>::create(
        s1,
        b"reinit-old".to_vec(),
        rmls::types::Credential::Basic(b"alice".to_vec()),
        &[1u8; 32],
        caps_all.clone(),
        lt,
        vec![],
        vec![],
        rmls::group::GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let (b_kp, b_sec) = rmls::group::Group::<LibcruxPqProvider>::create_key_package(
        s1,
        rmls::types::Credential::Basic(b"bob".to_vec()),
        &[2u8; 32],
        caps_all.clone(),
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let st = a
        .create_commit(
            vec![rmls::proposals::Proposal::Add(Box::new(b_kp.clone()))],
            false,
            vec![],
            false,
            None,
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let w = st.welcome.clone().unwrap();
    a.merge_staged_commit(st).unwrap();
    let mut b = rmls::group::Group::<LibcruxPqProvider>::join_from_welcome(
        &w,
        &b_kp,
        &b_sec,
        None,
        rmls::group::GroupConfig::default(),
        &|_| None,
    )
    .unwrap();

    // ReInit to 0x0020
    let reinit = rmls::proposals::Proposal::ReInit(rmls::proposals::ReInitProposal {
        group_id: b"reinit-pq-0020".to_vec(),
        version: rmls::types::ProtocolVersion::Mls10,
        cipher_suite: s2,
        extensions: vec![],
    });
    let st_r = a
        .create_commit(vec![reinit], false, vec![], false, None, &|_| None, &mut rng)
        .unwrap();
    let rc = st_r.commit_message.clone().unwrap();
    a.merge_staged_commit(st_r).unwrap();
    let rmls::group::ProcessedMessage::StagedCommit(bst) =
        b.process_message(&rc, None, &|_| None).unwrap()
    else {
        panic!("expected reinit commit");
    };
    b.merge_staged_commit(*bst).unwrap();

    let (b_kp2, b_sec2) = rmls::group::Group::<LibcruxPqProvider>::create_key_package(
        s2,
        rmls::types::Credential::Basic(b"bob".to_vec()),
        &[4u8; 32],
        caps_all.clone(),
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let (mut a2, w2) = rmls::group::Group::<RustCryptoProvider>::create_resumption_group(
        &a,
        rmls::types::ResumptionPskUsage::Reinit,
        b"reinit-pq-0020".to_vec(),
        s2,
        vec![],
        rmls::types::Credential::Basic(b"alice".to_vec()),
        &[3u8; 32],
        caps_all,
        lt,
        vec![],
        vec![b_kp2.clone()],
        None,
        rmls::group::GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let mut b2 = rmls::group::Group::<LibcruxPqProvider>::join_reinit_from_welcome(
        &b,
        &w2,
        &b_kp2,
        &b_sec2,
        None,
        None,
        rmls::group::GroupConfig::default(),
    )
    .unwrap();
    assert_eq!(a2.epoch_authenticator().unwrap(), b2.epoch_authenticator().unwrap());
    let ct = a2
        .create_application_message(b"hello-pq-after-reinit", vec![], &mut rng)
        .unwrap();
    let rmls::group::ProcessedMessage::Application { plaintext, .. } =
        b2.process_message(&ct, None, &|_| None).unwrap()
    else {
        panic!("expected app");
    };
    assert_eq!(plaintext, b"hello-pq-after-reinit");
    println!("PASS ReInit 0x0001 -> 0x0020 cross-backend (rmls-rc <-> rmls-libcrux)");
}

fn scenario_randomized_differential(suite: u16, rounds: usize, epochs_per_round: usize) {
    let pool = available_kinds(suite);

    let mut rng = Lcg(0xDEAD_BEEF ^ (suite as u64));
    let mut total_epochs = 0usize;

    for r in 0..rounds {
        let mut next_id = 1u64;
        let k0 = pool[rng.usize(pool.len())];
        let mut p0 = spawn(k0, suite, b"m0", rng.peer_seed());
        p0.create_group(&format!("rand-{suite:04x}-{r}").into_bytes());
        let mut peers: Vec<Box<dyn InteropPeer>> = vec![p0];

        // Seed 2–3 initial members
        for _ in 0..2 {
            let k = pool[rng.usize(pool.len())];
            let mut newcomer = spawn(k, suite, format!("m{next_id}").as_bytes(), rng.peer_seed());
            next_id += 1;
            let kp = newcomer.create_key_package();
            let c = rng.usize(peers.len());
            let b = peers[c].commit_add(&kp, false);
            for (i, p) in peers.iter_mut().enumerate() {
                if i != c {
                    p.process_commit(&b.commit_wire, false);
                }
            }
            newcomer.join_welcome(b.welcome_wire.as_ref().unwrap());
            peers.push(newcomer);
        }

        for e in 0..epochs_per_round {
            let action = rng.usize(10);
            if action < 3 && peers.len() < 6 {
                // Add
                let k = pool[rng.usize(pool.len())];
                let mut newcomer = spawn(k, suite, format!("m{next_id}").as_bytes(), rng.peer_seed());
                next_id += 1;
                let kp = newcomer.create_key_package();
                let c = rng.usize(peers.len());
                let priv_commit = matches!(
                    peers[c].kind(),
                    ImplKind::RmlsRustCrypto | ImplKind::RmlsLibcruxPq | ImplKind::Zmls
                ) && (rng.next() & 1 == 0);
                let b = peers[c].commit_add(&kp, priv_commit);
                for (i, p) in peers.iter_mut().enumerate() {
                    if i != c {
                        p.process_commit(&b.commit_wire, false);
                    }
                }
                newcomer.join_welcome(b.welcome_wire.as_ref().unwrap());
                peers.push(newcomer);
            } else if action < 5 && peers.len() > 2 {
                // Remove (including ghost-parent shrinking!)
                let c = rng.usize(peers.len());
                let mut v = rng.usize(peers.len());
                if v == c {
                    v = (c + 1) % peers.len();
                }
                let v_leaf = peers[v].own_leaf();
                let b = peers[c].commit_remove(v_leaf, false);
                for (i, p) in peers.iter_mut().enumerate() {
                    if i != c {
                        p.process_commit(&b.commit_wire, i == v);
                    }
                }
                peers.remove(v);
            } else if action == 5 && peers.len() < 6 {
                // ExternalCommit join
                let exp_idx = rng.usize(peers.len());
                let gi = peers[exp_idx].export_group_info();
                let k = pool[rng.usize(pool.len())];
                let mut newcomer = spawn(k, suite, format!("ext{next_id}").as_bytes(), rng.peer_seed());
                next_id += 1;
                let commit_wire = newcomer.external_join(&gi);
                for p in peers.iter_mut() {
                    p.process_commit(&commit_wire, false);
                }
                peers.push(newcomer);
            } else if action == 6
                && peers.len() > 2
                && peers.iter().all(|p| p.kind() != ImplKind::MlsRs)
            {
                // SelfRemove when all active peers support draft-11 SelfRemove
                let leaver = rng.usize(peers.len());
                let committer = (leaver + 1) % peers.len();
                let sr = peers[leaver].propose_self_remove();
                for (i, p) in peers.iter_mut().enumerate() {
                    if i != leaver {
                        p.process_proposal(&sr);
                    }
                }
                let b = peers[committer].commit_pending(false);
                for (i, p) in peers.iter_mut().enumerate() {
                    if i != committer {
                        p.process_commit(&b.commit_wire, i == leaver);
                    }
                }
                peers.remove(leaver);
            } else {
                // Self-update commit
                let c = rng.usize(peers.len());
                let priv_commit = matches!(
                    peers[c].kind(),
                    ImplKind::RmlsRustCrypto | ImplKind::RmlsLibcruxPq | ImplKind::Zmls
                ) && (rng.next() & 1 == 0);
                let b = peers[c].commit_update(priv_commit);
                for (i, p) in peers.iter_mut().enumerate() {
                    if i != c {
                        p.process_commit(&b.commit_wire, false);
                    }
                }
            }

            // Check convergence + application traffic every epoch
            let ref_st = peers[0].state();
            for p in peers.iter_mut().skip(1) {
                assert_eq!(p.state(), ref_st, "divergence suite={suite:#06x} r={r} e={e}");
            }
            let s = rng.usize(peers.len());
            let payload = format!("r{r}-e{e}");
            let ct = peers[s].encrypt_app(payload.as_bytes());
            for (i, p) in peers.iter_mut().enumerate() {
                if i != s {
                    assert_eq!(p.decrypt_app(&ct), payload.as_bytes());
                }
            }
            total_epochs += 1;
        }
    }

    println!(
        "PASS randomized 4-way differential suite={suite:#06x} rounds={rounds} total_epochs={total_epochs}"
    );
}

struct InteropRng(u64);
impl rand_core::TryRng for InteropRng {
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
impl rand_core::TryCryptoRng for InteropRng {}

fn scenario_external_commit_with_remove(suite: u16) {
    // ExternalCommit + inline Remove (self-resync): rmls resyncs an existing member while
    // OpenMLS and (on classical suites) mls-rs (or rmls-libcrux on PQ suites) merge & converge!
    let cs = rmls::types::CipherSuite::from_u16(suite).unwrap();
    let mut rng = InteropRng(0xE100 ^ u64::from(suite));

    let mut creator = RmlsPeer::<RustCryptoProvider>::new(
        ImplKind::RmlsRustCrypto,
        suite,
        b"resync-creator",
        1100,
    );
    creator.create_group(&format!("ext-rem-{suite:04x}").into_bytes());

    let mut peer_a = spawn(ImplKind::OpenMls, suite, b"resync-omls", 1101);
    let kp_a = peer_a.create_key_package();
    let cb1 = creator.commit_add(&kp_a, false);
    peer_a.join_welcome(cb1.welcome_wire.as_ref().unwrap());

    let third_kind = if suite == 0x0001 || suite == 0x0003 {
        ImplKind::MlsRs
    } else {
        ImplKind::RmlsLibcruxPq
    };
    let mut peer_b = spawn(third_kind, suite, b"resync-third", 1102);
    let kp_b = peer_b.create_key_package();
    let cb2 = creator.commit_add(&kp_b, false);
    peer_a.process_commit(&cb2.commit_wire, false);
    peer_b.join_welcome(cb2.welcome_wire.as_ref().unwrap());

    // Resync `creator` (leaf 0) using a fresh rmls-libcrux instance with identical credential!
    let gi = peer_a.export_group_info();
    let caps = rmls::types::Capabilities {
        versions: vec![1],
        cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
        extensions: vec![
            rmls::types::Extension::APP_DATA_DICTIONARY,
            rmls::types::Extension::LAST_RESORT_LEGACY,
            0xff01,
        ],
        proposals: vec![8, 9, 10],
        credentials: vec![1],
    };
    let (resynced_g, ext_wire) = rmls::group::Group::<LibcruxPqProvider>::join_by_external_commit(
        &gi,
        None,
        rmls::types::Credential::Basic(b"resync-creator".to_vec()),
        &[0x44u8; 32],
        caps,
        vec![],
        vec![rmls::proposals::Proposal::Remove(creator.own_leaf())],
        vec![],
        rmls::group::GroupConfig::default(),
        &|_| None,
        &mut rng,
    )
    .expect("rmls external resync with inline Remove");

    peer_a.process_commit(&ext_wire, false);
    peer_b.process_commit(&ext_wire, false);

    let mut resynced_peer = RmlsPeer::<LibcruxPqProvider>::new(
        ImplKind::RmlsLibcruxPq,
        suite,
        b"resync-creator",
        1103,
    );
    resynced_peer.group = Some(resynced_g);
    let _ = cs;

    let mut peers: Vec<Box<dyn InteropPeer>> = vec![Box::new(resynced_peer), peer_a, peer_b];
    verify_convergence(&mut peers, &format!("ext-commit-remove-{suite:04x}"));
    println!(
        "PASS ExternalCommit+Remove resync interop (rmls <-> OpenMLS <-> {}) suite={suite:#06x}",
        third_kind.name()
    );
}

fn scenario_nonempty_gce_and_external_psk(suite: u16) {
    // Non-empty GroupContextExtensions (0xff01) + External PSK committed across rmls <-> OpenMLS (<-> mls-rs)!
    let cs = rmls::types::CipherSuite::from_u16(suite).unwrap();
    let mut rng = InteropRng(0xE200 ^ u64::from(suite));
    let psk_id = b"interop-ext-psk-1".to_vec();
    let psk_secret = vec![0xA5u8; cs.hash_len()];

    let mut rmls_p =
        RmlsPeer::<RustCryptoProvider>::new(ImplKind::RmlsRustCrypto, suite, b"gce-rmls", 1200);
    rmls_p.create_group(&format!("gce-psk-{suite:04x}").into_bytes());

    let mut omls_p = openmls_peer::OpenMlsPeer::new(suite, b"gce-omls");
    omls_p.store_external_psk(&psk_id, &psk_secret);
    let omls_kp = omls_p.create_key_package();
    let cb1 = rmls_p.commit_add(&omls_kp, false);
    omls_p.join_welcome(cb1.welcome_wire.as_ref().unwrap());

    let mut mlsrs_opt = if suite == 0x0001 || suite == 0x0003 {
        let mut mp =
            mlsrs_peer::new_mlsrs_peer_with_psk(suite, b"gce-mlsrs", psk_id.clone(), psk_secret.clone());
        let mkp = mp.create_key_package();
        let cb2 = rmls_p.commit_add(&mkp, false);
        omls_p.process_commit(&cb2.commit_wire, false);
        mp.join_welcome(cb2.welcome_wire.as_ref().unwrap());
        Some(mp)
    } else {
        None
    };

    // 1. Commit non-empty GroupContextExtensions (RequiredCapabilities + 0xff01) with UpdatePath
    use rmls::codec::Encode as _;
    let req_caps_bytes = rmls::types::RequiredCapabilities {
        extension_types: vec![0xff01],
        proposal_types: vec![],
        credential_types: vec![rmls::types::Credential::BASIC_TYPE],
    }
    .to_bytes()
    .unwrap();
    let st_gce = rmls_p
        .group
        .as_mut()
        .unwrap()
        .create_commit(
            vec![rmls::proposals::Proposal::GroupContextExtensions(vec![
                rmls::types::Extension {
                    extension_type: rmls::types::Extension::REQUIRED_CAPABILITIES,
                    extension_data: req_caps_bytes,
                },
                rmls::types::Extension {
                    extension_type: 0xff01,
                    extension_data: b"custom-gce-payload-v1".to_vec(),
                },
            ])],
            false,
            vec![],
            false,
            None,
            &|_| None,
            &mut rng,
        )
        .expect("non-empty GCE commit");
    let gce_wire = st_gce.commit_message.clone().unwrap();
    rmls_p.group.as_mut().unwrap().merge_staged_commit(st_gce).unwrap();
    omls_p.process_commit(&gce_wire, false);
    if let Some(ref mut mp) = mlsrs_opt {
        mp.process_commit(&gce_wire, false);
    }

    // 2. Commit External PSK across all peers!
    let mut nonce = vec![0u8; cs.hash_len()];
    rand_core::Rng::fill_bytes(&mut rng, &mut nonce);
    let psk_lookup = |pid: &rmls::types::PreSharedKeyId| match &pid.psk {
        rmls::types::Psk::External(id) if id == &psk_id => {
            Some(rmls::types::SecretBytes::from_slice(&psk_secret))
        }
        _ => None,
    };
    let st_psk = rmls_p
        .group
        .as_mut()
        .unwrap()
        .create_commit(
            vec![rmls::proposals::Proposal::PreSharedKey(
                rmls::types::PreSharedKeyId {
                    psk: rmls::types::Psk::External(psk_id.clone()),
                    psk_nonce: nonce,
                },
            )],
            false,
            vec![],
            false,
            None,
            &psk_lookup,
            &mut rng,
        )
        .expect("external PSK commit");
    let psk_wire = st_psk.commit_message.clone().unwrap();
    rmls_p.group.as_mut().unwrap().merge_staged_commit(st_psk).unwrap();
    omls_p.process_commit(&psk_wire, false);
    if let Some(ref mut mp) = mlsrs_opt {
        mp.process_commit(&psk_wire, false);
    }

    let mut peers: Vec<Box<dyn InteropPeer>> = vec![Box::new(rmls_p), Box::new(omls_p)];
    if let Some(mp) = mlsrs_opt {
        peers.push(mp);
    }
    verify_convergence(&mut peers, &format!("nonempty-gce-psk-{suite:04x}"));
    println!("PASS non-empty GCE + External PSK interop suite={suite:#06x}");
}

fn scenario_real_private_commits_from_peers(suite: u16) {
    // REAL PrivateMessage commits generated by OpenMLS (PURE_CIPHERTEXT_WIRE_FORMAT_POLICY)
    // and (on classical suites) mls-rs (encrypt_control = true) processed & merged by rmls!
    // 1. OpenMLS private-commit peer -> rmls (RustCrypto + LibcruxPq)
    let mut omls_priv = openmls_peer::OpenMlsPeer::new_private(suite, b"omls-priv");
    omls_priv.create_group(&format!("priv-omls-{suite:04x}").into_bytes());
    let mut rmls_rc =
        RmlsPeer::<RustCryptoProvider>::new(ImplKind::RmlsRustCrypto, suite, b"rmls-rc-p", 1300);
    let mut rmls_lc =
        RmlsPeer::<LibcruxPqProvider>::new(ImplKind::RmlsLibcruxPq, suite, b"rmls-lc-p", 1301);

    let kp_rc = rmls_rc.create_key_package();
    let cb1 = omls_priv.commit_add(&kp_rc, true);
    rmls_rc.join_welcome(cb1.welcome_wire.as_ref().unwrap());

    let kp_lc = rmls_lc.create_key_package();
    let cb2 = omls_priv.commit_add(&kp_lc, true);
    // Verify cb2 is genuinely a PrivateMessage wire format (0x0002)!
    let hdr = rmls::framing::peek_wire_header(&cb2.commit_wire).expect("peek omls priv commit");
    assert_eq!(hdr.wire_format, rmls::types::WireFormat::PrivateMessage);
    rmls_rc.process_commit(&cb2.commit_wire, false);
    rmls_lc.join_welcome(cb2.welcome_wire.as_ref().unwrap());

    // OpenMLS private update commit -> both rmls backends
    let cb3 = omls_priv.commit_update(true);
    let hdr3 = rmls::framing::peek_wire_header(&cb3.commit_wire).expect("peek omls priv update");
    assert_eq!(hdr3.wire_format, rmls::types::WireFormat::PrivateMessage);
    rmls_rc.process_commit(&cb3.commit_wire, false);
    rmls_lc.process_commit(&cb3.commit_wire, false);

    // rmls private update commit -> OpenMLS (PURE_CIPHERTEXT policy!) + rmls-libcrux
    let cb4 = rmls_rc.commit_update(true);
    omls_priv.process_commit(&cb4.commit_wire, false);
    rmls_lc.process_commit(&cb4.commit_wire, false);

    let mut peers: Vec<Box<dyn InteropPeer>> =
        vec![Box::new(omls_priv), Box::new(rmls_rc), Box::new(rmls_lc)];
    verify_convergence(&mut peers, &format!("priv-omls-{suite:04x}"));

    // 2. mls-rs private-commit peer -> rmls (classical suites 0x0001 / 0x0003)
    if suite == 0x0001 || suite == 0x0003 {
        let mut mlsrs_priv = mlsrs_peer::new_mlsrs_private_peer(suite, b"mlsrs-priv");
        mlsrs_priv.create_group(&format!("priv-mlsrs-{suite:04x}").into_bytes());
        let mut r1 = RmlsPeer::<RustCryptoProvider>::new(
            ImplKind::RmlsRustCrypto,
            suite,
            b"rmls-rc-m",
            1310,
        );
        let mut r2 = RmlsPeer::<LibcruxPqProvider>::new(
            ImplKind::RmlsLibcruxPq,
            suite,
            b"rmls-lc-m",
            1311,
        );
        let kp1 = r1.create_key_package();
        let m1 = mlsrs_priv.commit_add(&kp1, true);
        r1.join_welcome(m1.welcome_wire.as_ref().unwrap());

        let kp2 = r2.create_key_package();
        let m2 = mlsrs_priv.commit_add(&kp2, true);
        let h2 = rmls::framing::peek_wire_header(&m2.commit_wire).expect("peek mlsrs priv commit");
        assert_eq!(h2.wire_format, rmls::types::WireFormat::PrivateMessage);
        r1.process_commit(&m2.commit_wire, false);
        r2.join_welcome(m2.welcome_wire.as_ref().unwrap());

        let m3 = mlsrs_priv.commit_update(true);
        let h3 = rmls::framing::peek_wire_header(&m3.commit_wire).expect("peek mlsrs priv update");
        assert_eq!(h3.wire_format, rmls::types::WireFormat::PrivateMessage);
        r1.process_commit(&m3.commit_wire, false);
        r2.process_commit(&m3.commit_wire, false);

        let mut mpeers: Vec<Box<dyn InteropPeer>> =
            vec![mlsrs_priv, Box::new(r1), Box::new(r2)];
        verify_convergence(&mut mpeers, &format!("priv-mlsrs-{suite:04x}"));
    }

    let senders = if suite == 0x0001 || suite == 0x0003 {
        "OpenMLS/mls-rs"
    } else {
        "OpenMLS"
    };
    println!("PASS real PrivateMessage commits from {senders} -> rmls suite={suite:#06x}");
}

fn scenario_draft11_external_commit(suite: u16) {
    // Draft-11 ExternalCommit carrying AppDataUpdate + AppEphemeral + pending SelfRemove reference
    // across rmls (RustCrypto) <-> rmls (LibcruxPq) on all 4 suites!
    let cs = rmls::types::CipherSuite::from_u16(suite).unwrap();
    let mut rng = InteropRng(0xE300 ^ u64::from(suite));
    let comp_id = 0xFF33u16;
    let caps = rmls::types::Capabilities {
        versions: vec![1],
        cipher_suites: vec![0x0001, 0x0003, 0x0010, 0x0020],
        extensions: vec![rmls::types::Extension::APP_DATA_DICTIONARY],
        proposals: vec![8, 9, 10],
        credentials: vec![1],
    };
    let lt = rmls::types::Lifetime {
        not_before: 1,
        not_after: 4_000_000_000,
    };
    let dict_ext = vec![rmls::types::Extension {
        extension_type: rmls::types::Extension::APP_DATA_DICTIONARY,
        extension_data: rmls::extensions::encode_dictionary(&[rmls::extensions::ComponentData {
            component_id: rmls::extensions::COMP_APP_COMPONENTS,
            data: rmls::extensions::encode_component_list(&[comp_id]).unwrap(),
        }])
        .unwrap(),
    }];

    let mut alice = rmls::group::Group::<RustCryptoProvider>::create(
        cs,
        format!("d11-ext-{suite:04x}").into_bytes(),
        rmls::types::Credential::Basic(b"alice".to_vec()),
        &[11u8; 32],
        caps.clone(),
        lt,
        dict_ext.clone(),
        dict_ext.clone(),
        rmls::group::GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let (b_kp, b_sec) = rmls::group::Group::<LibcruxPqProvider>::create_key_package(
        cs,
        rmls::types::Credential::Basic(b"bob".to_vec()),
        &[12u8; 32],
        caps.clone(),
        lt,
        dict_ext.clone(),
        vec![],
        &mut rng,
    )
    .unwrap();
    let st = alice
        .create_commit(
            vec![rmls::proposals::Proposal::Add(Box::new(b_kp.clone()))],
            false,
            vec![],
            false,
            None,
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let w = st.welcome.clone().unwrap();
    alice.merge_staged_commit(st).unwrap();
    let mut bob = rmls::group::Group::<LibcruxPqProvider>::join_from_welcome(
        &w,
        &b_kp,
        &b_sec,
        None,
        rmls::group::GroupConfig::default(),
        &|_| None,
    )
    .unwrap();

    // Bob issues a SelfRemove; Alice queues it and exports GroupInfo
    let (sr_wire, _sr_ref) = bob.propose_self_remove(vec![], &mut rng).unwrap();
    assert!(matches!(
        alice.process_message(&sr_wire, None, &|_| None).unwrap(),
        rmls::group::ProcessedMessage::Proposal { .. }
    ));
    let gi = alice.export_group_info(true, true, &mut rng).unwrap();

    // Carol joins via draft-11 ExternalCommit referencing Bob's SelfRemove + inline AppDataUpdate + AppEphemeral!
    let pending_srs = vec![sr_wire];
    let opts = rmls::group::ExternalCommitOptions {
        pending_self_removes: &pending_srs,
        ..rmls::group::ExternalCommitOptions::default()
    };
    let (carol, ext_wire) =
        rmls::group::Group::<LibcruxPqProvider>::join_by_external_commit_with_options(
            &gi,
            None,
            rmls::types::Credential::Basic(b"carol".to_vec()),
            &[13u8; 32],
            caps,
            dict_ext,
            vec![
                rmls::proposals::Proposal::AppDataUpdate {
                    component_id: comp_id,
                    op: rmls::extensions::AppDataUpdateOp::Update(b"ext-join-state".to_vec()),
                },
                rmls::proposals::Proposal::AppEphemeral {
                    component_id: comp_id,
                    data: b"ext-join-ephemeral".to_vec(),
                },
            ],
            vec![],
            rmls::group::GroupConfig::default(),
            opts,
            &|_| None,
            &mut rng,
        )
        .expect("draft-11 ExternalCommit with AppDataUpdate+AppEphemeral+SelfRemove");

    let rmls::group::ProcessedMessage::StagedCommit(a_st) =
        alice.process_message(&ext_wire, None, &|_| None).unwrap()
    else {
        panic!("expected commit");
    };
    alice.merge_staged_commit(*a_st).unwrap();
    let rmls::group::ProcessedMessage::StagedCommit(b_st) =
        bob.process_message(&ext_wire, None, &|_| None).unwrap()
    else {
        panic!("expected commit");
    };
    assert!(b_st.self_removed());
    assert_eq!(alice.epoch_authenticator().unwrap(), carol.epoch_authenticator().unwrap());
    assert_eq!(alice.tree_hash(), carol.tree_hash());
    println!("PASS draft-11 ExternalCommit (AppDataUpdate+AppEphemeral+SelfRemove) suite={suite:#06x}");
}

fn scenario_branch_and_reinit_cross_peer() {
    // 1. Branch across rmls (RustCrypto) <-> rmls (LibcruxPq) on 0x0020 (including past-epoch Branch PSK!)
    let mut rng = InteropRng(0xE400);
    let s2 = rmls::types::CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;
    let caps = rmls::types::Capabilities::default_for_suite(s2);
    let lt = rmls::types::Lifetime {
        not_before: 1,
        not_after: 4_000_000_000,
    };
    let mut a = rmls::group::Group::<RustCryptoProvider>::create(
        s2,
        b"branch-parent".to_vec(),
        rmls::types::Credential::Basic(b"alice".to_vec()),
        &[21u8; 32],
        caps.clone(),
        lt,
        vec![],
        vec![],
        rmls::group::GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let (b_kp, b_sec) = rmls::group::Group::<LibcruxPqProvider>::create_key_package(
        s2,
        rmls::types::Credential::Basic(b"bob".to_vec()),
        &[22u8; 32],
        caps.clone(),
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let st = a
        .create_commit(
            vec![rmls::proposals::Proposal::Add(Box::new(b_kp.clone()))],
            false,
            vec![],
            false,
            None,
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let w = st.welcome.clone().unwrap();
    a.merge_staged_commit(st).unwrap();
    let mut b = rmls::group::Group::<LibcruxPqProvider>::join_from_welcome(
        &w,
        &b_kp,
        &b_sec,
        None,
        rmls::group::GroupConfig::default(),
        &|_| None,
    )
    .unwrap();

    // Create Branch at epoch 1, then advance parent to epoch 2 BEFORE Bob joins the Branch
    // (proves past-epoch Branch PSK lookup works across backends!)
    let (b_kp2, b_sec2) = rmls::group::Group::<LibcruxPqProvider>::create_key_package(
        s2,
        rmls::types::Credential::Basic(b"bob".to_vec()),
        &[22u8; 32],
        caps.clone(),
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let (mut br_a, br_w) = rmls::group::Group::<RustCryptoProvider>::create_resumption_group(
        &a,
        rmls::types::ResumptionPskUsage::Branch,
        b"branch-child".to_vec(),
        s2,
        vec![],
        rmls::types::Credential::Basic(b"alice".to_vec()),
        &[21u8; 32],
        caps,
        lt,
        vec![],
        vec![b_kp2.clone()],
        None,
        rmls::group::GroupConfig::default(),
        &mut rng,
    )
    .unwrap();

    let st_adv = a
        .create_commit(vec![], false, vec![], false, None, &|_| None, &mut rng)
        .unwrap();
    let adv_w = st_adv.commit_message.clone().unwrap();
    a.merge_staged_commit(st_adv).unwrap();
    let rmls::group::ProcessedMessage::StagedCommit(b_adv) =
        b.process_message(&adv_w, None, &|_| None).unwrap()
    else {
        panic!();
    };
    b.merge_staged_commit(*b_adv).unwrap();

    let mut br_b = rmls::group::Group::<LibcruxPqProvider>::join_branch_from_welcome(
        &b,
        &br_w,
        &b_kp2,
        &b_sec2,
        None,
        None,
        rmls::group::GroupConfig::default(),
    )
    .expect("join Branch using past-epoch resumption PSK");
    assert_eq!(br_a.epoch_authenticator().unwrap(), br_b.epoch_authenticator().unwrap());
    let ct = br_a
        .create_application_message(b"branch-pq-msg", vec![], &mut rng)
        .unwrap();
    let rmls::group::ProcessedMessage::Application { plaintext, .. } =
        br_b.process_message(&ct, None, &|_| None).unwrap()
    else {
        panic!();
    };
    assert_eq!(plaintext, b"branch-pq-msg");

    // 2. ReInit commit processed across rmls <-> OpenMLS (0x0001 -> 0x0020)!
    let mut r_old = RmlsPeer::<RustCryptoProvider>::new(
        ImplKind::RmlsRustCrypto,
        0x0001,
        b"reinit-alice",
        1400,
    );
    r_old.create_group(b"reinit-omls-old");
    let mut o_old = openmls_peer::OpenMlsPeer::new(0x0001, b"reinit-bob");
    let o_kp = o_old.create_key_package();
    let cb = r_old.commit_add(&o_kp, false);
    o_old.join_welcome(cb.welcome_wire.as_ref().unwrap());
    let st_re = r_old
        .group
        .as_mut()
        .unwrap()
        .create_commit(
            vec![rmls::proposals::Proposal::ReInit(
                rmls::proposals::ReInitProposal {
                    group_id: b"reinit-omls-new".to_vec(),
                    version: rmls::types::ProtocolVersion::Mls10,
                    cipher_suite: s2,
                    extensions: vec![],
                },
            )],
            false,
            vec![],
            false,
            None,
            &|_| None,
            &mut rng,
        )
        .expect("rmls ReInit commit for OpenMLS");
    let re_wire = st_re.commit_message.clone().unwrap();
    r_old.group.as_mut().unwrap().merge_staged_commit(st_re).unwrap();
    o_old.process_commit(&re_wire, false);
    assert!(r_old.group.as_ref().unwrap().is_suspended());
    assert!(!o_old.group.as_ref().unwrap().is_active());

    println!("PASS Branch (0x0020 past-epoch PSK) + ReInit commit interop (rmls <-> OpenMLS)");
}

fn main() {
    let rounds: usize = std::env::var("RMLS_INTEROP_ROUNDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(50);
    let epochs_per_round: usize = std::env::var("RMLS_INTEROP_EPOCHS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(10);

    for suite in [0x0001u16, 0x0003, 0x0010, 0x0020] {
        scenario_mixed_5way_and_ghost_parent(suite);
        scenario_external_commit(suite);
        scenario_external_commit_with_remove(suite);
        scenario_self_remove(suite);
        scenario_fork_convergence(suite);
        scenario_update_proposal_and_gce(suite);
        scenario_nonempty_gce_and_external_psk(suite);
        scenario_real_private_commits_from_peers(suite);
        scenario_draft11_external_commit(suite);
    }
    scenario_reinit_cross_suite();
    scenario_branch_and_reinit_cross_peer();

    for suite in [0x0001u16, 0x0003, 0x0010, 0x0020] {
        let r = if suite >= 0x0010 {
            (rounds / 2).max(10)
        } else {
            rounds
        };
        scenario_randomized_differential(suite, r, epochs_per_round);
    }

    let mut total_neg_cases = 0usize;
    for suite in [0x0001u16, 0x0003, 0x0010, 0x0020] {
        total_neg_cases += negative_diff::run_negative_differential_suite(suite);
    }
    println!("PASS ALL NEGATIVE DIFFERENTIAL SUITES ({total_neg_cases} suite-cases).");

    println!("ALL 4-WAY DIFFERENTIAL INTEROP SUITES PASSED.");
}
