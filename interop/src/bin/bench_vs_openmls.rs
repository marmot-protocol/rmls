//! Fair, reproducible head-to-head benchmark:
//! `rmls` (`RustCryptoProvider` & `LibcruxPqProvider`) vs `OpenMLS` (`0.10.0-rc.1` / `openmls_libcrux_crypto`).
//!
//! Run with:
//! `cargo run --manifest-path interop/Cargo.toml --release --bin bench_vs_openmls`

use std::time::{Duration, Instant};

use openmls::prelude::{
    BasicCredential, Capabilities as OmlsCaps, Ciphersuite as OmlsSuite, CredentialType,
    CredentialWithKey, ExtensionType, GroupId, KeyPackage as OmlsKp, LeafNodeParameters,
    MIXED_PLAINTEXT_WIRE_FORMAT_POLICY, MlsGroup, MlsGroupCreateConfig, MlsGroupJoinConfig,
    MlsMessageBodyIn, MlsMessageIn, MlsMessageOut, OpenMlsProvider as _, ProcessedMessageContent,
    ProposalType, StagedWelcome,
};
use openmls_basic_credential::SignatureKeyPair;
use openmls_libcrux_crypto::Provider as OmlsProvider;
use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::crypto::{CryptoProvider, LibcruxPqProvider, RustCryptoProvider};
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::proposals::Proposal;
use rmls::types::{Capabilities, CipherSuite, Credential, Lifetime};
use tls_codec::{DeserializeBytes as _, Serialize as _};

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

fn median_us(mut samples: Vec<Duration>) -> f64 {
    samples.sort();
    let mid = samples.len() / 2;
    samples[mid].as_secs_f64() * 1_000_000.0
}

fn fmt_us(us: f64) -> String {
    if us >= 1_000.0 {
        format!("{:.2} ms", us / 1_000.0)
    } else {
        format!("{:.1} us", us)
    }
}

fn setup_rmls_pair<P: CryptoProvider>(
    suite: CipherSuite,
    n_members: usize,
) -> (Group<P>, Group<P>, DetRng) {
    let mut rng = DetRng(0xBEEF_0000 ^ (n_members as u64) ^ u64::from(suite.id()));
    let mut sa = [0u8; 32];
    rng.fill_bytes(&mut sa);
    let caps = Capabilities::default_for_suite(suite);
    let lt = Lifetime {
        not_before: 1,
        not_after: 4_000_000_000,
    };
    let mut alice = Group::<P>::create(
        suite,
        format!("bench-rmls-{:04x}-{n_members}", suite.id()).into_bytes(),
        Credential::Basic(b"m0".to_vec()),
        &sa,
        caps.clone(),
        lt,
        vec![],
        vec![],
        GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let mut props = Vec::with_capacity(n_members - 1);
    let mut bob_kp_sec = None;
    for i in 1..n_members {
        let mut sk = [0u8; 32];
        rng.fill_bytes(&mut sk);
        let (kp, sec) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(format!("m{i}").into_bytes()),
            &sk,
            caps.clone(),
            lt,
            vec![],
            vec![],
            &mut rng,
        )
        .unwrap();
        if i == 1 {
            bob_kp_sec = Some((kp.clone(), sec));
        }
        props.push(Proposal::Add(Box::new(kp)));
    }
    let st = alice
        .create_commit(props, false, vec![], false, Some(2000), &|_| None, &mut rng)
        .unwrap();
    let w = st.welcome.clone().unwrap();
    alice.merge_staged_commit(st).unwrap();
    let (bkp, bsec) = bob_kp_sec.unwrap();
    let bob = Group::<P>::join_from_welcome(&w, &bkp, &bsec, None, GroupConfig::default(), &|_| None)
        .unwrap();
    (alice, bob, rng)
}

fn omls_caps(suite: OmlsSuite) -> OmlsCaps {
    OmlsCaps::new(
        None,
        Some(&[suite]),
        Some(&[ExtensionType::LastResort, ExtensionType::AppDataDictionary]),
        Some(&[ProposalType::SelfRemove]),
        Some(&[CredentialType::Basic]),
    )
}

fn omls_enc(m: MlsMessageOut) -> Vec<u8> {
    m.tls_serialize_detached().unwrap()
}

fn omls_dec(b: &[u8]) -> MlsMessageIn {
    MlsMessageIn::tls_deserialize_exact_bytes(b).unwrap()
}

struct OmlsNode {
    p: OmlsProvider,
    sk: SignatureKeyPair,
    g: MlsGroup,
}

fn setup_openmls_pair(suite_id: u16, n_members: usize) -> (OmlsNode, OmlsNode) {
    let suite = OmlsSuite::try_from(suite_id).unwrap();
    let pa = OmlsProvider::new().unwrap();
    let ska = SignatureKeyPair::new(suite.signature_algorithm()).unwrap();
    let cred_a = CredentialWithKey {
        credential: BasicCredential::new(b"m0".to_vec()).into(),
        signature_key: ska.to_public_vec().into(),
    };
    let cfg = MlsGroupCreateConfig::builder()
        .wire_format_policy(MIXED_PLAINTEXT_WIRE_FORMAT_POLICY)
        .ciphersuite(suite)
        .capabilities(omls_caps(suite))
        .use_ratchet_tree_extension(true)
        .build();
    let gid = GroupId::from_slice(format!("bench-omls-{suite_id:04x}-{n_members}").as_bytes());
    let mut ga = MlsGroup::new_with_group_id(&pa, &ska, &cfg, gid, cred_a).unwrap();

    let pb = OmlsProvider::new().unwrap();
    let skb = SignatureKeyPair::new(suite.signature_algorithm()).unwrap();
    let cred_b = CredentialWithKey {
        credential: BasicCredential::new(b"m1".to_vec()).into(),
        signature_key: skb.to_public_vec().into(),
    };
    let b_kpb = OmlsKp::builder()
        .leaf_node_capabilities(omls_caps(suite))
        .build(suite, &pb, &skb, cred_b)
        .unwrap();
    let mut kps = vec![b_kpb.key_package().clone()];
    for i in 2..n_members {
        let pi = OmlsProvider::new().unwrap();
        let ski = SignatureKeyPair::new(suite.signature_algorithm()).unwrap();
        let ci = CredentialWithKey {
            credential: BasicCredential::new(format!("m{i}").into_bytes()).into(),
            signature_key: ski.to_public_vec().into(),
        };
        let kpb = OmlsKp::builder()
            .leaf_node_capabilities(omls_caps(suite))
            .build(suite, &pi, &ski, ci)
            .unwrap();
        kps.push(kpb.key_package().clone());
    }
    let (_, w_out, _) = ga.add_members(&pa, &ska, &kps).unwrap();
    ga.merge_pending_commit(&pa).unwrap();

    let w_bytes = omls_enc(w_out);
    let MlsMessageBodyIn::Welcome(w_in) = omls_dec(&w_bytes).extract() else {
        panic!("expected welcome");
    };
    let jcfg = MlsGroupJoinConfig::builder()
        .wire_format_policy(MIXED_PLAINTEXT_WIRE_FORMAT_POLICY)
        .use_ratchet_tree_extension(true)
        .build();
    let gb = StagedWelcome::new_from_welcome(&pb, &jcfg, w_in, None)
        .unwrap()
        .into_group(&pb)
        .unwrap();
    (
        OmlsNode {
            p: pa,
            sk: ska,
            g: ga,
        },
        OmlsNode {
            p: pb,
            sk: skb,
            g: gb,
        },
    )
}

fn bench_rmls_enc_dec<P: CryptoProvider>(suite: CipherSuite, n: usize, iters: usize) -> f64 {
    let (mut a, mut b, mut rng) = setup_rmls_pair::<P>(suite, n);
    let payload = [0x42u8; 128];
    for _ in 0..5 {
        let w = a.create_application_message(&payload, vec![], &mut rng).unwrap();
        let _ = b.process_message(&w, Some(2000), &|_| None).unwrap();
    }
    let mut times = Vec::with_capacity(iters);
    for _ in 0..iters {
        let t0 = Instant::now();
        let w = a.create_application_message(&payload, vec![], &mut rng).unwrap();
        let ProcessedMessage::Application { plaintext, .. } =
            b.process_message(&w, Some(2000), &|_| None).unwrap()
        else {
            panic!();
        };
        assert_eq!(plaintext.len(), 128);
        times.push(t0.elapsed());
    }
    median_us(times)
}

fn bench_omls_enc_dec(suite_id: u16, n: usize, iters: usize) -> f64 {
    let (mut a, mut b) = setup_openmls_pair(suite_id, n);
    let payload = [0x42u8; 128];
    for _ in 0..5 {
        let w = omls_enc(a.g.create_message(&a.p, &a.sk, &payload).unwrap());
        let pm = omls_dec(&w).try_into_protocol_message().unwrap();
        let _ = b.g.process_message(&b.p, pm).unwrap();
    }
    let mut times = Vec::with_capacity(iters);
    for _ in 0..iters {
        let t0 = Instant::now();
        let w = omls_enc(a.g.create_message(&a.p, &a.sk, &payload).unwrap());
        let pm = omls_dec(&w).try_into_protocol_message().unwrap();
        let ProcessedMessageContent::ApplicationMessage(app) =
            b.g.process_message(&b.p, pm).unwrap().into_content()
        else {
            panic!();
        };
        assert_eq!(app.into_bytes().len(), 128);
        times.push(t0.elapsed());
    }
    median_us(times)
}

fn bench_rmls_commit_rt<P: CryptoProvider>(suite: CipherSuite, n: usize, iters: usize) -> f64 {
    let (mut a, mut b, mut rng) = setup_rmls_pair::<P>(suite, n);
    // Warm up tree hash cache / steady state (1 initial update)
    let st0 = a
        .create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng)
        .unwrap();
    let w0 = st0.commit_message.clone().unwrap();
    a.merge_staged_commit(st0).unwrap();
    let ProcessedMessage::StagedCommit(bs0) = b.process_message(&w0, Some(2000), &|_| None).unwrap()
    else {
        panic!()
    };
    b.merge_staged_commit(*bs0).unwrap();

    let mut times = Vec::with_capacity(iters);
    for _ in 0..iters {
        let t0 = Instant::now();
        let st = a
            .create_commit(vec![], false, vec![], false, Some(2000), &|_| None, &mut rng)
            .unwrap();
        let cw = st.commit_message.clone().unwrap();
        a.merge_staged_commit(st).unwrap();
        let ProcessedMessage::StagedCommit(bst) =
            b.process_message(&cw, Some(2000), &|_| None).unwrap()
        else {
            panic!()
        };
        b.merge_staged_commit(*bst).unwrap();
        times.push(t0.elapsed());
    }
    median_us(times)
}

fn bench_omls_commit_rt(suite_id: u16, n: usize, iters: usize) -> f64 {
    let (mut a, mut b) = setup_openmls_pair(suite_id, n);
    // Warm up 1 steady commit
    let c0 = a.g.self_update(&a.p, &a.sk, LeafNodeParameters::default()).unwrap();
    let w0 = omls_enc(c0.commit().clone());
    a.g.merge_pending_commit(&a.p).unwrap();
    let pm0 = omls_dec(&w0).try_into_protocol_message().unwrap();
    let ProcessedMessageContent::StagedCommitMessage(sc0) =
        b.g.process_message(&b.p, pm0).unwrap().into_content()
    else {
        panic!()
    };
    b.g.merge_staged_commit(&b.p, *sc0).unwrap();

    let mut times = Vec::with_capacity(iters);
    for _ in 0..iters {
        let t0 = Instant::now();
        let c = a.g.self_update(&a.p, &a.sk, LeafNodeParameters::default()).unwrap();
        let cw = omls_enc(c.commit().clone());
        a.g.merge_pending_commit(&a.p).unwrap();
        let pm = omls_dec(&cw).try_into_protocol_message().unwrap();
        let ProcessedMessageContent::StagedCommitMessage(sc) =
            b.g.process_message(&b.p, pm).unwrap().into_content()
        else {
            panic!()
        };
        b.g.merge_staged_commit(&b.p, *sc).unwrap();
        times.push(t0.elapsed());
    }
    median_us(times)
}

fn bench_rmls_restore<P: CryptoProvider>(suite: CipherSuite, n: usize, iters: usize) -> (f64, usize) {
    let (a, _, _) = setup_rmls_pair::<P>(suite, n);
    let mac_key = [0x42u8; 32];
    let snap = a.snapshot(&mac_key).unwrap();
    let mut times = Vec::with_capacity(iters);
    for _ in 0..iters {
        let t0 = Instant::now();
        let g = Group::<P>::restore(&snap, &mac_key, Some(a.group_id()), 0, 0).unwrap();
        assert_eq!(g.epoch(), a.epoch());
        times.push(t0.elapsed());
    }
    (median_us(times), snap.len())
}

fn bench_omls_load(suite_id: u16, n: usize, iters: usize) -> f64 {
    let (a, _) = setup_openmls_pair(suite_id, n);
    let gid = a.g.group_id().clone();
    let mut times = Vec::with_capacity(iters);
    for _ in 0..iters {
        let t0 = Instant::now();
        let g = MlsGroup::load(a.p.storage(), &gid).unwrap().unwrap();
        assert_eq!(g.epoch(), a.g.epoch());
        times.push(t0.elapsed());
    }
    median_us(times)
}

fn main() {
    let s1 = CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519;
    let s2 = CipherSuite::Mls256XwingChacha20Poly1305Sha384MlDsa44;

    println!("=== Head-to-Head Runtime Benchmark: rmls (RustCrypto & LibcruxPq) vs OpenMLS ===");

    for (label, suite, n, iters) in [
        ("0x0001 encrypt+decrypt (N=100, 128B)", s1, 100, 200),
        ("0x0020 encrypt+decrypt (N=100, 128B)", s2, 100, 200),
    ] {
        let rc = bench_rmls_enc_dec::<RustCryptoProvider>(suite, n, iters);
        let lc = bench_rmls_enc_dec::<LibcruxPqProvider>(suite, n, iters);
        let om = bench_omls_enc_dec(suite.id(), n, iters);
        println!(
            "{label:<42} | rmls-rc: {:>9} | rmls-lc: {:>9} | OpenMLS: {:>9} | speedup: {:.2}x",
            fmt_us(rc),
            fmt_us(lc),
            fmt_us(om),
            om / rc
        );
    }

    for (label, suite, n, iters) in [
        ("0x0001 commit roundtrip (N=100)", s1, 100, 20),
        ("0x0020 commit roundtrip (N=100)", s2, 100, 15),
    ] {
        let rc = bench_rmls_commit_rt::<RustCryptoProvider>(suite, n, iters);
        let lc = bench_rmls_commit_rt::<LibcruxPqProvider>(suite, n, iters);
        let om = bench_omls_commit_rt(suite.id(), n, iters);
        println!(
            "{label:<42} | rmls-rc: {:>9} | rmls-lc: {:>9} | OpenMLS: {:>9} | speedup(rc/lc): {:.2}x / {:.2}x",
            fmt_us(rc),
            fmt_us(lc),
            fmt_us(om),
            om / rc,
            om / lc
        );
    }

    for (label, suite, n, iters) in [
        ("0x0001 snapshot restore / load (N=100)", s1, 100, 50),
        ("0x0001 snapshot restore / load (N=500)", s1, 500, 20),
        ("0x0020 snapshot restore / load (N=100)", s2, 100, 30),
        ("0x0020 snapshot restore / load (N=500)", s2, 500, 15),
    ] {
        let (rc, sz) = bench_rmls_restore::<RustCryptoProvider>(suite, n, iters);
        let (lc, _) = bench_rmls_restore::<LibcruxPqProvider>(suite, n, iters);
        let om = bench_omls_load(suite.id(), n, iters);
        println!(
            "{label:<42} | rmls-rc: {:>9} | rmls-lc: {:>9} | OpenMLS: {:>9} | snap: {:.1} KiB | speedup: {:.2}x",
            fmt_us(rc),
            fmt_us(lc),
            fmt_us(om),
            sz as f64 / 1024.0,
            om / rc
        );
    }
}
