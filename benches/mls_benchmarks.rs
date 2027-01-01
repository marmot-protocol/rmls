//! Honest Criterion performance benchmarks for `rmls` across group sizes (10, 100, 500 members)
//! and suites (`0x0001` classical vs `0x0020` post-quantum X-Wing + ML-DSA-44):
//! - Exact N-member fixtures (10, 100, 500 — never N+1).
//! - Uses `iter_batched` so setup clones are excluded from measured commit latency.
//! - Covers steady-state `O(log N)` commits, sparse (unmerged-leaf) commits, dirty-tree hash,
//!   snapshot v2 encode/restore, application encrypt+decrypt, and 100/500-member batch Welcome!

use std::hint::black_box;

use criterion::{BatchSize, BenchmarkId, Criterion, criterion_group, criterion_main};
use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::crypto::{CryptoProvider, RustCryptoProvider};
#[cfg(feature = "libcrux-pq")]
use rmls::crypto::LibcruxPqProvider;
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::proposals::Proposal;
use rmls::types::{Capabilities, CipherSuite, Credential, KeyPackage, Lifetime};

struct BenchRng(u64);
impl TryRng for BenchRng {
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
impl TryCryptoRng for BenchRng {}

/// Build an EXACT `n`-member group (`alice.member_count() == n`), returning `(alice, bob)`.
/// When `steady_state == true`, performs one full commit after batch-adds so internal parent nodes
/// are populated (`O(log N)` TreeKEM resolution); when `false`, leaves fresh unmerged-leaf sparse tree.
fn build_exact_n_member_group<P: CryptoProvider>(
    suite: CipherSuite,
    n: usize,
    seed: u64,
    steady_state: bool,
) -> (Group<P>, Group<P>) {
    assert!(n >= 2);
    let mut rng = BenchRng(seed);
    let caps = Capabilities::default_for_suite(suite);
    let lt = Lifetime {
        not_before: 0,
        not_after: 4_000_000_000,
    };
    let mut a_seed = [0u8; 32];
    rng.fill_bytes(&mut a_seed);
    let mut alice = Group::<P>::create(
        suite,
        format!("bench-{}-{n}", suite.id()).into_bytes(),
        Credential::Basic(b"m0".to_vec()),
        &a_seed,
        caps.clone(),
        lt,
        vec![],
        vec![],
        GroupConfig::default(),
        &mut rng,
    )
    .expect("create");

    // Add n - 2 members first (or n - 1 if n <= 257), leaving exact room for Bob so total == n!
    let target_adds = if n <= 257 { n - 1 } else { n - 2 };
    let mut add_props = Vec::with_capacity(target_adds);
    let mut bob_pair = None;
    for i in 1..=target_adds {
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        let (kp, sec) = Group::<P>::create_key_package(
            suite,
            Credential::Basic(format!("m{i}").into_bytes()),
            &s,
            caps.clone(),
            lt,
            vec![],
            vec![],
            &mut rng,
        )
        .expect("kp");
        if i == 1 {
            bob_pair = Some((kp.clone(), sec));
        }
        add_props.push(Proposal::Add(Box::new(kp)));
    }
    let mut welcome_for_bob = None;
    for chunk in add_props.chunks(256) {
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
        if welcome_for_bob.is_none() {
            welcome_for_bob = st.welcome.clone();
        }
        alice.merge_staged_commit(st).expect("merge");
    }

    let mut bob = if n <= 257 {
        let (b_kp, b_sec) = bob_pair.unwrap();
        Group::<P>::join_from_welcome(
            welcome_for_bob.as_ref().unwrap(),
            &b_kp,
            &b_sec,
            None,
            GroupConfig::default(),
            &|_| None,
        )
        .expect("bob join")
    } else {
        // Join Bob as the Nth member via ExternalCommit -> exact member_count() == n!
        let gi = alice.export_group_info(true, true, &mut rng).expect("gi");
        let mut s = [0u8; 32];
        rng.fill_bytes(&mut s);
        let (b, ext_c) = Group::<P>::join_by_external_commit(
            &gi,
            None,
            Credential::Basic(b"bob-nth".to_vec()),
            &s,
            caps,
            vec![],
            vec![],
            vec![],
            GroupConfig::default(),
            &|_| None,
            &mut rng,
        )
        .expect("ext join");
        let ProcessedMessage::StagedCommit(st) = alice
            .process_message(&ext_c, Some(1000), &|_| None)
            .expect("alice ext")
        else {
            panic!("expected commit");
        };
        alice.merge_staged_commit(*st).expect("merge ext");
        b
    };

    if steady_state {
        // One commit by Alice populates internal parent nodes on Alice's path
        let st = alice
            .create_commit(vec![], false, vec![], false, Some(1000), &|_| None, &mut rng)
            .expect("steady commit");
        let cw = st.commit_message.clone().unwrap();
        alice.merge_staged_commit(st).expect("merge steady");
        let ProcessedMessage::StagedCommit(bst) = bob
            .process_message(&cw, Some(1000), &|_| None)
            .expect("bob steady")
        else {
            panic!("expected commit");
        };
        bob.merge_staged_commit(*bst).expect("bob merge steady");
    }

    assert_eq!(alice.member_count(), n);
    assert_eq!(bob.member_count(), n);
    (alice, bob)
}

fn make_key_packages<P: CryptoProvider>(
    suite: CipherSuite,
    count: usize,
    seed: u64,
) -> Vec<KeyPackage> {
    let mut rng = BenchRng(seed);
    let caps = Capabilities::default_for_suite(suite);
    let lt = Lifetime {
        not_before: 0,
        not_after: 4_000_000_000,
    };
    (0..count)
        .map(|i| {
            let mut s = [0u8; 32];
            rng.fill_bytes(&mut s);
            Group::<P>::create_key_package(
                suite,
                Credential::Basic(format!("joiner-{i}").into_bytes()),
                &s,
                caps.clone(),
                lt,
                vec![],
                vec![],
                &mut rng,
            )
            .expect("kp")
            .0
        })
        .collect()
}

fn bench_app_messaging(c: &mut Criterion) {
    let mut group = c.benchmark_group("app_encrypt_decrypt");
    let suites = [
        ("0x0001", CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519),
        ("0x0020", CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44),
    ];
    for (sname, suite) in suites {
        for &n in &[10usize, 100, 500] {
            let (mut alice, mut bob) =
                build_exact_n_member_group::<RustCryptoProvider>(suite, n, 10 + n as u64, true);
            let mut rng = BenchRng(999);
            group.bench_with_input(
                BenchmarkId::new(format!("{sname}_encrypt_decrypt"), n),
                &n,
                |b, _| {
                    b.iter(|| {
                        let wire = alice
                            .create_application_message(
                                black_box(b"hello world bench payload"),
                                vec![],
                                &mut rng,
                            )
                            .unwrap();
                        let ProcessedMessage::Application { plaintext, .. } =
                            bob.process_message(&wire, Some(1000), &|_| None).unwrap()
                        else {
                            panic!("expected app");
                        };
                        black_box(plaintext);
                    });
                },
            );
        }
    }
    group.finish();
}

fn bench_snapshot_and_restore(c: &mut Criterion) {
    let mut group = c.benchmark_group("snapshot_and_restore");
    group.sample_size(20);
    let mac_key = [0x42u8; 32];
    let suites = [
        ("0x0001", CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519),
        ("0x0020", CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44),
    ];
    for (sname, suite) in suites {
        for &n in &[10usize, 100, 500] {
            let (alice, _bob) =
                build_exact_n_member_group::<RustCryptoProvider>(suite, n, 100 + n as u64, true);
            let snap = alice.snapshot(&mac_key).unwrap();
            group.bench_with_input(
                BenchmarkId::new(format!("{sname}_snapshot_encode"), n),
                &n,
                |b, _| {
                    b.iter(|| {
                        black_box(alice.snapshot(&mac_key).unwrap());
                    });
                },
            );
            group.bench_with_input(
                BenchmarkId::new(format!("{sname}_snapshot_restore"), n),
                &n,
                |b, _| {
                    b.iter(|| {
                        black_box(
                            Group::<RustCryptoProvider>::restore(
                                &snap,
                                &mac_key,
                                Some(alice.group_id()),
                                0,
                                0,
                            )
                            .unwrap(),
                        );
                    });
                },
            );
        }
    }
    group.finish();
}

fn bench_commit_and_tree_hash(c: &mut Criterion) {
    let mut group = c.benchmark_group("commit_update_and_tree_hash");
    group.sample_size(15);
    let suites = [
        ("0x0001", CipherSuite::Mls128DhkemX25519Aes128GcmSha256Ed25519),
        ("0x0020", CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44),
    ];
    for (sname, suite) in suites {
        for &n in &[10usize, 100] {
            let (alice, bob) =
                build_exact_n_member_group::<RustCryptoProvider>(suite, n, 200 + n as u64, true);
            let (alice_sparse, bob_sparse) =
                build_exact_n_member_group::<RustCryptoProvider>(suite, n, 300 + n as u64, false);
            let leaf0 = alice.tree().leaf(0).unwrap().clone();

            // 1. Cached O(1) tree_hash vs Dirty O(log N) incremental tree_hash
            group.bench_with_input(
                BenchmarkId::new(format!("{sname}_tree_hash_cached"), n),
                &n,
                |b, _| {
                    b.iter(|| {
                        black_box(alice.tree().tree_hash::<RustCryptoProvider>(suite).unwrap());
                    });
                },
            );
            group.bench_with_input(
                BenchmarkId::new(format!("{sname}_tree_hash_dirty_leaf"), n),
                &n,
                |b, _| {
                    b.iter_batched(
                        || {
                            let mut t = alice.tree().clone();
                            t.blank_path(0).unwrap();
                            t
                        },
                        |mut t| {
                            let _ = &leaf0;
                            black_box(
                                t.compute_and_cache_tree_hash::<RustCryptoProvider>(suite)
                                    .unwrap(),
                            );
                        },
                        BatchSize::SmallInput,
                    );
                },
            );

            // 2. Steady-state O(log N) Commit roundtrip (excluding setup clone via iter_batched!)
            group.bench_with_input(
                BenchmarkId::new(format!("{sname}_commit_steady"), n),
                &n,
                |b, _| {
                    let mut rng = BenchRng(333);
                    b.iter_batched(
                        || (alice.clone(), bob.clone()),
                        |(mut a, mut bo)| {
                            let st = a
                                .create_commit(
                                    vec![],
                                    false,
                                    vec![],
                                    false,
                                    Some(1000),
                                    &|_| None,
                                    &mut rng,
                                )
                                .unwrap();
                            let cw = st.commit_message.clone().unwrap();
                            a.merge_staged_commit(st).unwrap();
                            let ProcessedMessage::StagedCommit(bst) =
                                bo.process_message(&cw, Some(1000), &|_| None).unwrap()
                            else {
                                panic!("expected commit");
                            };
                            bo.merge_staged_commit(*bst).unwrap();
                            black_box(bo.epoch());
                        },
                        BatchSize::SmallInput,
                    );
                },
            );

            // 3. Sparse (unmerged-leaf) Commit roundtrip
            group.bench_with_input(
                BenchmarkId::new(format!("{sname}_commit_sparse"), n),
                &n,
                |b, _| {
                    let mut rng = BenchRng(334);
                    b.iter_batched(
                        || (alice_sparse.clone(), bob_sparse.clone()),
                        |(mut a, mut bo)| {
                            let st = a
                                .create_commit(
                                    vec![],
                                    false,
                                    vec![],
                                    false,
                                    Some(1000),
                                    &|_| None,
                                    &mut rng,
                                )
                                .unwrap();
                            let cw = st.commit_message.clone().unwrap();
                            a.merge_staged_commit(st).unwrap();
                            let ProcessedMessage::StagedCommit(bst) =
                                bo.process_message(&cw, Some(1000), &|_| None).unwrap()
                            else {
                                panic!("expected commit");
                            };
                            bo.merge_staged_commit(*bst).unwrap();
                            black_box(bo.epoch());
                        },
                        BatchSize::SmallInput,
                    );
                },
            );
        }
    }

    // 4. Batch Welcome benchmarks (100-member & 500-member PQ 0x0020)
    let pq = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;
    for &batch_n in &[100usize, 500] {
        let kps = make_key_packages::<RustCryptoProvider>(pq, batch_n - 1, 700 + batch_n as u64);
        let props: Vec<Proposal> = kps.into_iter().map(|kp| Proposal::Add(Box::new(kp))).collect();
        let mut rng_init = BenchRng(800 + batch_n as u64);
        let mut a_seed = [0u8; 32];
        rng_init.fill_bytes(&mut a_seed);
        let base_alice = Group::<RustCryptoProvider>::create(
            pq,
            format!("bench-welcome-{batch_n}").into_bytes(),
            Credential::Basic(b"creator".to_vec()),
            &a_seed,
            Capabilities::default_for_suite(pq),
            Lifetime {
                not_before: 0,
                not_after: 4_000_000_000,
            },
            vec![],
            vec![],
            GroupConfig::default(),
            &mut rng_init,
        )
        .unwrap();
        group.sample_size(10);
        group.bench_with_input(
            BenchmarkId::new("0x0020_batch_welcome", batch_n),
            &batch_n,
            |b, _| {
                let mut rng = BenchRng(900 + batch_n as u64);
                b.iter_batched(
                    || (base_alice.clone(), props.clone()),
                    |(mut a, ps)| {
                        let st = a
                            .create_commit(ps, false, vec![], false, Some(1000), &|_| None, &mut rng)
                            .unwrap();
                        black_box(st.welcome.unwrap().len());
                    },
                    BatchSize::SmallInput,
                );
            },
        );
    }

    #[cfg(feature = "libcrux-pq")]
    {
        let suite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;
        let (alice_lc, bob_lc) =
            build_exact_n_member_group::<LibcruxPqProvider>(suite, 10, 400, true);
        group.bench_function("0x0020_libcrux_pq_commit_steady_10", |b| {
            let mut rng = BenchRng(444);
            b.iter_batched(
                || (alice_lc.clone(), bob_lc.clone()),
                |(mut a, mut bo)| {
                    let st = a
                        .create_commit(vec![], false, vec![], false, Some(1000), &|_| None, &mut rng)
                        .unwrap();
                    let cw = st.commit_message.clone().unwrap();
                    a.merge_staged_commit(st).unwrap();
                    let ProcessedMessage::StagedCommit(bst) =
                        bo.process_message(&cw, Some(1000), &|_| None).unwrap()
                    else {
                        panic!("expected commit");
                    };
                    bo.merge_staged_commit(*bst).unwrap();
                    black_box(bo.epoch());
                },
                BatchSize::SmallInput,
            );
        });
    }
    group.finish();
}

criterion_group!(
    benches,
    bench_app_messaging,
    bench_snapshot_and_restore,
    bench_commit_and_tree_hash
);
criterion_main!(benches);
