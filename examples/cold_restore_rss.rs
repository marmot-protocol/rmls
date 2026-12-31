//! Isolated cold-process helper for measuring exact OS peak RSS of a 1,000-member `0x0020`
//! (X-Wing + ML-DSA-44) Snapshot v2 restore (mobile <24 MiB Apple NSE memory gate).
//!
//! Usage:
//!   cold_restore_rss write <path> [n_members]
//!   cold_restore_rss restore <path>

use std::env;
use std::fs;
use std::time::Instant;

use rand_core::{Rng, TryCryptoRng, TryRng};
use rmls::crypto::RustCryptoProvider;
use rmls::group::{Group, GroupConfig};
use rmls::proposals::Proposal;
use rmls::types::{Capabilities, CipherSuite, Credential, Lifetime};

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

const MAC_KEY: [u8; 32] = [0x77u8; 32];

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(String::as_str).unwrap_or("");
    let path = args.get(2).expect("usage: cold_restore_rss <write|restore> <path> [n]");

    match mode {
        "write" => {
            let n: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1000);
            let suite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;
            let mut rng = DetRng(0xC01D_0000 + n as u64);
            let caps = Capabilities::default_for_suite(suite);
            let lt = Lifetime {
                not_before: 100,
                not_after: 4_000_000_000,
            };
            let mut a_seed = [0u8; 32];
            rng.fill_bytes(&mut a_seed);
            let mut alice = Group::<RustCryptoProvider>::create(
                suite,
                b"cold-rss-1000".to_vec(),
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
            let mut adds = Vec::with_capacity(n - 1);
            for i in 1..n {
                let mut s = [0u8; 32];
                rng.fill_bytes(&mut s);
                let (kp, _) = Group::<RustCryptoProvider>::create_key_package(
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
                adds.push(Proposal::Add(Box::new(kp)));
            }
            for chunk in adds.chunks(256) {
                let st = alice
                    .create_commit(chunk.to_vec(), false, vec![], false, Some(1000), &|_| None, &mut rng)
                    .expect("commit");
                alice.merge_staged_commit(st).expect("merge");
            }
            // Add one more commit so past_epochs has 2 compact epochs populated (worst-case NSE snapshot)
            let st = alice
                .create_commit(vec![], false, vec![], false, Some(1000), &|_| None, &mut rng)
                .expect("steady commit");
            alice.merge_staged_commit(st).expect("merge");
            assert_eq!(alice.member_count(), n);
            let snap = alice.snapshot(&MAC_KEY).expect("snapshot");
            fs::write(path, &snap).expect("write snapshot");
            println!(
                "wrote n={} snapshot_bytes={} ({:.2} MiB)",
                n,
                snap.len(),
                snap.len() as f64 / (1024.0 * 1024.0)
            );
        }
        "restore" => {
            let bytes = fs::read(path).expect("read snapshot");
            let t0 = Instant::now();
            let g = Group::<RustCryptoProvider>::restore(&bytes, &MAC_KEY, Some(b"cold-rss-1000"), 0, 0)
                .expect("restore");
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
            println!(
                "restored members={} epoch={} snap_mib={:.2} elapsed_ms={:.2}",
                g.member_count(),
                g.epoch(),
                bytes.len() as f64 / (1024.0 * 1024.0),
                elapsed_ms
            );
        }
        _ => panic!("unknown mode: {mode}"),
    }
}
