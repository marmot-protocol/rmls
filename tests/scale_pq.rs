//! Large-group post-quantum (`0x0020`: X-Wing + ChaCha20 + SHA-384 + ML-DSA-44) scale tests
//! (500 and 1,000 members) + generic MLS API ergonomics tests (`members`, `export_ratchet_tree`,
//! `restore` vs `restore_verified`, `join_from_welcome_at`, `join_reinit_from_welcome`,
//! `join_branch_from_welcome`, `create_external_proposal`).

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::codec::Writer;
use rmls::crypto::{CryptoProvider, RustCryptoProvider};
#[cfg(feature = "libcrux-pq")]
use rmls::crypto::LibcruxPqProvider;
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::proposals::{Proposal, ReInitProposal};
use rmls::types::{
    Capabilities, CipherSuite, Credential, Error, Extension, ExternalSender, Lifetime,
    ProtocolVersion, ResumptionPskUsage,
};

struct ScaleRng(u64);
impl TryRng for ScaleRng {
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
impl TryCryptoRng for ScaleRng {}

fn run_pq_scale_test<P: CryptoProvider>(n_members: usize) {
    let suite = CipherSuite::Mls256XwingChacha20Poly1305Sha384MlDsa44;
    let mut rng = ScaleRng(0x5CA1_E000 + n_members as u64);
    let caps = Capabilities::default_for_suite(suite);
    let lt = Lifetime {
        not_before: 100,
        not_after: 4_000_000_000,
    };
    let mac_key = [0x77u8; 32];

    let mut a_seed = [0u8; 32];
    rng.fill_bytes(&mut a_seed);
    let mut alice = Group::<P>::create(
        suite,
        format!("scale-pq-{n_members}").into_bytes(),
        Credential::Basic(b"member-0".to_vec()),
        &a_seed,
        caps.clone(),
        lt,
        vec![],
        vec![],
        GroupConfig::default(),
        &mut rng,
    )
    .expect("create");

    let mut pending_adds = Vec::with_capacity(n_members - 1);
    for i in 1..n_members {
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        let (kp, _) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(format!("member-{i}").into_bytes()),
            &s,
            caps.clone(),
            lt,
            vec![],
            vec![],
            &mut rng,
        )
        .expect("kp");
        pending_adds.push(Proposal::Add(Box::new(kp)));
    }
    for chunk in pending_adds.chunks(256) {
        let st = alice
            .create_commit(
                chunk.to_vec(),
                false,
                vec![],
                false,
                Some(1000),
                &|_| None,
                &mut rng,
            )
            .expect("batch add");
        alice.merge_staged_commit(st).expect("merge");
    }
    assert_eq!(alice.member_count(), n_members);

    // Join one extra peer via ExternalCommit at full scale!
    let gi = alice.export_group_info(true, true, &mut rng).expect("gi");
    let mut b_seed = [0u8; 32];
    rng.fill_bytes(&mut b_seed);
    let (mut bob, ext_wire) = Group::<P>::join_by_external_commit(
        &gi,
        None,
        Credential::Basic(b"bob-scale".to_vec()),
        &b_seed,
        caps,
        vec![],
        vec![],
        vec![],
        GroupConfig::default(),
        &|_| None,
        &mut rng,
    )
    .expect("ext join at scale");

    let ProcessedMessage::StagedCommit(st) = alice
        .process_message(&ext_wire, Some(1000), &|_| None)
        .expect("alice process ext")
    else {
        panic!("expected commit");
    };
    alice.merge_staged_commit(*st).expect("merge ext");
    assert_eq!(alice.member_count(), n_members + 1);
    assert_eq!(alice.epoch_authenticator().unwrap(), bob.epoch_authenticator().unwrap());

    // Application message roundtrip at full scale
    let ct = alice
        .create_application_message(b"scale-pq-payload", vec![], &mut rng)
        .expect("encrypt");
    let ProcessedMessage::Application { plaintext, .. } = bob
        .process_message(&ct, Some(1000), &|_| None)
        .expect("decrypt")
    else {
        panic!("expected app");
    };
    assert_eq!(plaintext, b"scale-pq-payload");

    // Snapshot + trusted restore + strict restore_verified roundtrip (verifies >16 MiB snapshot cap too!)
    let snap = alice.snapshot(&mac_key).expect("snapshot at scale");
    if n_members == 1000 {
        // Compact past-epoch Snapshot v2 keeps 1,000-member PQ snapshot well below mobile budget!
        assert!(
            snap.len() < 12 * 1024 * 1024,
            "1000-member PQ snapshot too large: {} bytes",
            snap.len()
        );
    }
    let r_fast = Group::<P>::restore(&snap, &mac_key, Some(alice.group_id()), alice.revision(), 0)
        .expect("fast restore at scale");
    let r_strict =
        Group::<P>::restore_verified(&snap, &mac_key, Some(alice.group_id()), alice.revision(), 0)
            .expect("strict restore at scale");
    assert_eq!(r_fast.epoch_authenticator().unwrap(), alice.epoch_authenticator().unwrap());
    assert_eq!(r_strict.epoch_authenticator().unwrap(), alice.epoch_authenticator().unwrap());
    assert_eq!(r_fast.member_count(), n_members + 1);
    assert_eq!(
        r_fast.export_ratchet_tree().unwrap(),
        alice.export_ratchet_tree().unwrap()
    );
}

#[test]
fn scale_500_members_pq_rustcrypto() {
    run_pq_scale_test::<RustCryptoProvider>(500);
}

#[test]
fn scale_1000_members_pq_rustcrypto() {
    run_pq_scale_test::<RustCryptoProvider>(1000);
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn scale_500_members_pq_libcrux_pq() {
    run_pq_scale_test::<LibcruxPqProvider>(500);
}

#[cfg(feature = "libcrux-pq")]
#[test]
fn scale_1000_members_pq_libcrux_pq() {
    run_pq_scale_test::<LibcruxPqProvider>(1000);
}

#[test]
fn generic_mls_ergonomics_welcome_lifetime_reinit_branch_and_external_proposal() {
    let suite = CipherSuite::Mls256XwingChacha20Poly1305Sha384MlDsa44;
    let mut rng = ScaleRng(0xE060_1234);
    let caps = Capabilities::default_for_suite(suite);
    let lt = Lifetime {
        not_before: 100,
        not_after: 5000,
    };

    let mut ext_seed = [0u8; 32];
    let mut a_seed = [0u8; 32];
    let mut b_seed = [0u8; 32];
    let mut c_seed = [0u8; 32];
    rng.fill_bytes(&mut ext_seed);
    rng.fill_bytes(&mut a_seed);
    rng.fill_bytes(&mut b_seed);
    rng.fill_bytes(&mut c_seed);

    let ext_sender = ExternalSender {
        signature_key: RustCryptoProvider::sig_public_key(suite, &ext_seed),
        credential: Credential::Basic(b"ds-admin".to_vec()),
    };
    let mut es_w = Writer::new();
    es_w.write_vec(&[ext_sender]).unwrap();
    let gc_exts = vec![Extension {
        extension_type: Extension::EXTERNAL_SENDERS,
        extension_data: es_w.into_bytes(),
    }];

    let mut alice = Group::<RustCryptoProvider>::create(
        suite,
        b"ergonomics-gid".to_vec(),
        Credential::Basic(b"alice".to_vec()),
        &a_seed,
        caps.clone(),
        lt,
        vec![],
        gc_exts,
        GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let (b_kp, b_sec) = Group::<RustCryptoProvider>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &b_seed,
        caps.clone(),
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let st = alice
        .create_commit(
            vec![Proposal::Add(Box::new(b_kp.clone()))],
            false,
            vec![],
            false,
            Some(1000),
            &|_| None,
            &mut rng,
        )
        .unwrap();
    let w = st.welcome.clone().unwrap();
    alice.merge_staged_commit(st).unwrap();

    // join_from_welcome_at enforces leaf lifetime (expired at ts=9999, valid at ts=1000)
    assert!(matches!(
        Group::<RustCryptoProvider>::join_from_welcome_at(
            &w,
            &b_kp,
            &b_sec,
            None,
            Some(9999),
            GroupConfig::default(),
            &|_| None
        ),
        Err(Error::ExpiredLifetime)
    ));
    let mut bob = Group::<RustCryptoProvider>::join_from_welcome_at(
        &w,
        &b_kp,
        &b_sec,
        None,
        Some(1000),
        GroupConfig::default(),
        &|_| None,
    )
    .unwrap();
    assert_eq!(alice.member_count(), 2);
    assert_eq!(alice.member(1).unwrap().credential, Credential::Basic(b"bob".to_vec()));

    // create_external_proposal: ExternalSender(0) proposes adding Carol -> Alice & Bob accept & commit
    let (c_kp, c_sec) = Group::<RustCryptoProvider>::create_key_package(
        suite,
        Credential::Basic(b"carol".to_vec()),
        &c_seed,
        caps.clone(),
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let ext_prop = Group::<RustCryptoProvider>::create_external_proposal(
        suite,
        alice.group_id().to_vec(),
        alice.epoch(),
        0,
        Proposal::Add(Box::new(c_kp.clone())),
        vec![],
        &ext_seed,
        &mut rng,
    )
    .unwrap();
    assert!(matches!(
        alice.process_message(&ext_prop, Some(1000), &|_| None).unwrap(),
        ProcessedMessage::Proposal { .. }
    ));
    assert!(matches!(
        bob.process_message(&ext_prop, Some(1000), &|_| None).unwrap(),
        ProcessedMessage::Proposal { .. }
    ));
    let st_add_c = alice
        .create_commit(vec![], true, vec![], false, Some(1000), &|_| None, &mut rng)
        .unwrap();
    let c_w = st_add_c.welcome.clone().unwrap();
    let c_cm = st_add_c.commit_message.clone().unwrap();
    alice.merge_staged_commit(st_add_c).unwrap();
    let ProcessedMessage::StagedCommit(bst) =
        bob.process_message(&c_cm, Some(1000), &|_| None).unwrap()
    else {
        panic!("expected commit");
    };
    bob.merge_staged_commit(*bst).unwrap();
    let carol = Group::<RustCryptoProvider>::join_from_welcome_at(
        &c_w,
        &c_kp,
        &c_sec,
        None,
        Some(1000),
        GroupConfig::default(),
        &|_| None,
    )
    .unwrap();
    assert_eq!(carol.member_count(), 3);

    // Branch + join_branch_from_welcome
    let (b_kp_br, b_sec_br) = Group::<RustCryptoProvider>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &b_seed,
        caps.clone(),
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let (a_br, w_br) = Group::<RustCryptoProvider>::create_resumption_group(
        &alice,
        ResumptionPskUsage::Branch,
        b"branched-gid".to_vec(),
        suite,
        vec![],
        Credential::Basic(b"alice".to_vec()),
        &a_seed,
        caps.clone(),
        lt,
        vec![],
        vec![b_kp_br.clone()],
        Some(1000),
        GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let b_br = Group::<RustCryptoProvider>::join_branch_from_welcome(
        &bob,
        &w_br,
        &b_kp_br,
        &b_sec_br,
        None,
        Some(1000),
        GroupConfig::default(),
    )
    .unwrap();
    assert_eq!(a_br.epoch_authenticator().unwrap(), b_br.epoch_authenticator().unwrap());

    // ReInit + join_reinit_from_welcome
    let reinit = Proposal::ReInit(ReInitProposal {
        group_id: b"reinit-ergo".to_vec(),
        version: ProtocolVersion::Mls10,
        cipher_suite: suite,
        extensions: vec![],
    });
    let st_r = alice
        .create_commit(vec![reinit], false, vec![], false, Some(1000), &|_| None, &mut rng)
        .unwrap();
    let rc = st_r.commit_message.clone().unwrap();
    alice.merge_staged_commit(st_r).unwrap();
    let ProcessedMessage::StagedCommit(br) =
        bob.process_message(&rc, Some(1000), &|_| None).unwrap()
    else {
        panic!("expected reinit");
    };
    bob.merge_staged_commit(*br).unwrap();
    let (b_kp_ri, b_sec_ri) = Group::<RustCryptoProvider>::create_key_package(
        suite,
        Credential::Basic(b"bob".to_vec()),
        &b_seed,
        caps.clone(),
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let (c_kp_ri, _) = Group::<RustCryptoProvider>::create_key_package(
        suite,
        Credential::Basic(b"carol".to_vec()),
        &c_seed,
        caps.clone(),
        lt,
        vec![],
        vec![],
        &mut rng,
    )
    .unwrap();
    let (a_ri, w_ri) = Group::<RustCryptoProvider>::create_resumption_group(
        &alice,
        ResumptionPskUsage::Reinit,
        b"reinit-ergo".to_vec(),
        suite,
        vec![],
        Credential::Basic(b"alice".to_vec()),
        &a_seed,
        caps,
        lt,
        vec![],
        vec![b_kp_ri.clone(), c_kp_ri],
        Some(1000),
        GroupConfig::default(),
        &mut rng,
    )
    .unwrap();
    let b_ri = Group::<RustCryptoProvider>::join_reinit_from_welcome(
        &bob,
        &w_ri,
        &b_kp_ri,
        &b_sec_ri,
        None,
        Some(1000),
        GroupConfig::default(),
    )
    .unwrap();
    assert_eq!(a_ri.epoch_authenticator().unwrap(), b_ri.epoch_authenticator().unwrap());
}
