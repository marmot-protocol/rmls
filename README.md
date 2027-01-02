# rmls

**`rmls`** is a clean-room, `#![forbid(unsafe_code)]`, Sans-I/O pure-Rust implementation (zero proc-macros on portable/ARM targets) of
[MLS 1.0 (RFC 9420)](https://www.rfc-editor.org/rfc/rfc9420.html),
[`draft-ietf-mls-extensions-11`](https://www.ietf.org/archive/id/draft-ietf-mls-extensions-11.html), and
[`draft-ietf-mls-pq-ciphersuites-08`](https://www.ietf.org/archive/id/draft-ietf-mls-pq-ciphersuites-08.html), backed by [Lean 4 model proofs, bounded TLA+/TLC specs, and 15 Kani MIR harnesses](#formal-verification--testing).

Designed for predictable mobile and server deployments—targeting 24 MiB iOS Notification Service Extension (NSE) memory budgets and 256 KiB thread stacks—with post-quantum hybrid X-Wing + ML-DSA-44 support out of the box.

## Design Principles

- **Memory-safe & panic-free:** `#![forbid(unsafe_code)]` across the entire library crate. Zero `.unwrap()` / `.expect()` / unchecked indexing on untrusted wire or snapshot bytes.
- **Zero proc-macros on portable/ARM targets, zero C crypto dependencies (default):** Hand-written bounded TLS codec (`codec::{Reader, Writer}`) and `Error` enum. Pure RustCrypto + Dalek default backend (43 transitive crates, 0 proc-macros on `aarch64-apple-ios`, `aarch64-linux-android`, `aarch64-apple-darwin`, and `aarch64-unknown-linux-gnu`; on `x86_64`, upstream `curve25519-dalek` pulls `curve25519-dalek-derive` for AVX2/IFMA SIMD attributes, matching [CI](.github/workflows/ci.yml)); optional `--features libcrux-pq` backend swaps ML-KEM-768 to `libcrux-ml-kem` behind the same static-dispatch `CryptoProvider` trait.
- **100% deterministic & Sans-I/O:** No sockets, no async runtime, no ambient clock or RNG (`&mut impl CryptoRng` and `now_secs: Option<u64>` are caller-supplied), and no `StorageProvider` trait.
- **Atomic validate-first, mutate-last state machine:** Errors never leave `&mut Group` half-mutated. `NonzeroPadding` is rejected *before* signature verification and sender ratchet advance (zero ratchet burn); `Welcome` construction completes *before* local state transitions; `StagedCommit` exposes full pre-merge inspection (`LeafChange`, `committer_signature_key`, extensions, PSKs, skipped proposal refs).
- **Single canonical Snapshot v2 & NSE wake fast path:** Versioned binary `Snapshot` v2 (`RMLS`) with domain-separated HMAC-SHA256 + external AAD binding, compact `PastEpochState`, single-pass exact-pre-sized `SecretWriter` encoding (zero heap reallocations of secrets), crash-safe `StagedCommit::export` / `import` (`RMSC`), and zero-crypto `peek_wire_header(bytes)` so mobile extensions only load the target group.
- **Strict secret hygiene & 256 KiB stack discipline:** All key material lives in `ZeroizeOnDrop` non-`Copy` wrappers (`SecretBytes` / `SecretArray`); RFC 9420 §9.2 deletes `joiner_secret`, `welcome_secret`, `epoch_secret`, and `encryption_secret` immediately upon derivation; large PQ scratch workspaces are heap-boxed so all 4 suites pass guarded 256 KiB stack tests in release builds (and in debug builds when the consumer workspace sets `opt-level = 2` for `ml-kem`, `ml-dsa`, and `libcrux-ml-kem`, since Cargo ignores `[profile.dev.package.*]` in dependency crates).

## Supported Cipher Suites & Extensions

| Wire ID | Suite | KEM | AEAD | Hash | Signature |
| --- | --- | --- | --- | --- | --- |
| `0x0001` | `MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519` | X25519 | AES-128-GCM | SHA-256 | Ed25519 |
| `0x0003` | `MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519` | X25519 | ChaCha20-Poly1305 | SHA-256 | Ed25519 |
| `0x0010` | `MLS_128_MLKEM768X25519_AES128GCM_SHA256_Ed25519` | X-Wing (`0x647a`) | AES-128-GCM | SHA-256 | Ed25519 |
| `0x0020` | `MLS_128_MLKEM768X25519_CHACHA20POLY1305_SHA384_MLDSA44` | X-Wing (`0x647a`) | ChaCha20-Poly1305 | SHA-384 | ML-DSA-44 |

*(X-Wing `DeriveKeyPair` follows `draft-ietf-hpke-pq-05` §4 labeled SHAKE256 as normatively referenced by `draft-ietf-mls-pq-ciphersuites-08` §2, matching OpenMLS.)*

Supports RFC 9420 (`ExternalCommit`, `ReInit`, `Branch`, `PreSharedKey`, `GroupContextExtensions`, `LastResort`) and `draft-ietf-mls-extensions-11` (`AppDataDictionary`, `AppDataUpdate` with optional `AppComponentProcessor`, `AppEphemeral`, `SelfRemove`, `SafeAAD`, `AppAck`, `content_media_types`).

## Benchmarks: `rmls` vs `OpenMLS`

Measured on **Apple M5 Pro** (`rustc 1.100.1`, release profile) against `OpenMLS 0.10.0-rc.1` (`openmls_libcrux_crypto`, `draft-ietf-mls-pq-ciphersuites` + `extensions-draft`).

### Runtime (`cargo run --manifest-path interop/Cargo.toml --release --bin bench_vs_openmls`)

| Operation | `rmls` (`RustCrypto`) | `rmls` (`LibcruxPq`) | `OpenMLS` | Speedup (`rmls-rc` vs `OpenMLS`) |
| --- | ---: | ---: | ---: | ---: |
| `0x0001` encrypt + decrypt (`N=100`, 128 B) | **32.8 µs** | 33.0 µs | 59.5 µs | **1.81×** |
| `0x0020` encrypt + decrypt (`N=100`, 128 B) | 217.1 µs | 236.8 µs | **165.2 µs** | 0.76× |
| `0x0001` commit roundtrip (`N=100`) | 3.34 ms | 3.45 ms | **2.21 ms** | 0.66× |
| `0x0020` commit roundtrip (`N=100`) | **6.05 ms** | 7.56 ms | 12.62 ms | **2.09×** |
| `0x0001` snapshot restore / load (`N=100`) | 63.0 µs | **61.8 µs** | 233.2 µs | **3.70×** |
| `0x0001` snapshot restore / load (`N=500`) | 267.2 µs | **259.9 µs** | 976.7 µs | **3.65×** |
| `0x0020` snapshot restore / load (`N=100`) | **510.9 µs** | 512.6 µs | 4.41 ms | **8.63×** |
| `0x0020` snapshot restore / load (`N=500`) | 2.61 ms | **2.54 ms** | 42.55 ms | **16.28×** |

### Footprint & 1,000-Member PQ Mobile RSS

| Metric | `rmls` (default) | `OpenMLS` (`0.10-rc1` + `libcrux`) | Delta |
| --- | ---: | ---: | ---: |
| Transitive normal crates | **43** | 123 | **2.9× fewer** |
| Proc-macro crates (`aarch64` / ARM targets) | **0** | 8 | **Zero** (`x86_64` adds `curve25519-dalek-derive`) |
| Cold release build (minimal `0x0020` bin) | **3.4 s** | 23.6 s | **6.9× faster** |
| Stripped release binary (`0x0020`) | **686 KiB** | 2,375 KiB | **3.5× smaller** |
| 1,000-member `0x0020` Snapshot v2 size | **7.02 MiB** | — | — |
| 1,000-member `0x0020` isolated cold restore (macOS desktop) | **6.86 ms / 18.25 MiB footprint** (19.39 MiB max RSS) | — | Under 24 MiB NSE target* |

*\*`examples/cold_restore_rss.rs` measures an isolated macOS desktop process (`Group::restore` time vs. whole-process RSS/footprint including file load), not a full iOS host app-extension lifecycle; hosts should measure end-to-end memory inside their target iOS NSE process.*

Reproduce the isolated cold restore RSS check:
```sh
cargo build --release --example cold_restore_rss
target/release/examples/cold_restore_rss write /tmp/rmls_1000.snap
/usr/bin/time -l target/release/examples/cold_restore_rss restore /tmp/rmls_1000.snap
rm -f /tmp/rmls_1000.snap
```

## Formal Verification & Testing

| Layer | Scope & Invariants Proved | Negative Mutation / Gate |
| --- | --- | --- |
| **Lean 4** ([formal/lean/](formal/lean/)) | Universal `TreeMath` bijections, §12.1.3 truncation & wire-tree trailing-blank / right-half theorems + exhaustive LCA/copath check (`n ≤ 32`); universal `Codec` canonical varints (`∀v < 2^30`); universal `Protocol` (`∀d` SecretTree forward erasure + TreeKEM key-ownership & `filteredCopath` owned-key delivery) | `-DwarningAsError=true`, `#print axioms` asserts **0 `sorryAx` / 0 custom axioms** (`{propext, Classical.choice, Quot.sound}`), **6/6** injected mutations caught |
| **TLA+ / TLC** ([formal/tla/](formal/tla/)) | `RmlsGroup` (`2` members, `MaxRev=4`: epoch monotonicity, `ConsumedEqualsDelivered` zero-burn, `SelfRemove <= 1/epoch`, competing public/private commits), `RmlsMultiMemberDS` (3-member async DS + speculative ExternalCommit isolation), `RmlsMultiGroupSnapshot` (multi-step stage → CAS → publish crash windows & host-DB contracts) | **4/4** realistic invariant-specific mutants caught + **live 3-member `0x0020` Rust trace refinement** (`MaxRev=20`, incl. `NonzeroPadding`, `RejectStaleStaged`, delayed decrypt, `ReInit`) |
| **Kani MIR** ([src/kani_proofs.rs](src/kani_proofs.rs)) | **15 bounded model-checking proofs** directly on `rmls` Rust MIR (varints, `peek_wire_header`, `tree_math` LCA/bijections on `n ∈ 2..=8`, reuse-guard involution, non-circular 15-value RFC §13.5 & 8-value draft-11 GREASE tables, `PrivateMessage`, `SenderData`, `MessageRange`, media-type parser, stack+heap `expand_with_label`, AAD-bound Snapshot v2 MAC, `ActiveEpochSecrets`, `SecretTree::sender_data_key_nonce`) | **15/15** verified (`0` failures) |
| **Test Vectors & Scale** ([tests/](tests/)) | **460/460** applicable IETF RFC 9420 vector rows (with per-field round-trip and allowed-skip assertions), FIPS 203/204 + X-Wing KATs, dual-backend 256 KiB guarded-stack tests (release; debug with workspace PQ `opt-level = 2`), 500 & 1,000-member `0x0020` scale tests | Dual-backend parity (`RustCryptoProvider` + `LibcruxPqProvider`) |
| **Differential Interop** ([interop/](interop/)) | `rmls (RustCrypto)` ↔ `rmls (LibcruxPq)` ↔ `OpenMLS` (all 4 suites) ↔ `mls-rs` (`0x0001`/`0x0003`) + optional `zmls` via `ZMLS_REPO` across ghost-parent removals, `SelfRemove`, ExternalCommit+Remove, non-empty GCE, External PSK, real `PrivateMessage` commits, Branch/ReInit, and randomized multi-epoch lifecycles | Wired into [CI](.github/workflows/ci.yml) |
| **Coverage-Guided Fuzzing** ([fuzz/](fuzz/)) | 4 `cargo-fuzz` / libFuzzer + ASan targets: `fuzz_wire_roundtrip` (all 4 suites), `fuzz_snapshot_roundtrip` (real `0x0001`/`0x0020` v2 seeds + NonzeroPadding no-burn coverage assertions), `fuzz_stateful_group` (up to 16 members, all proposals, forks, `StagedCommit::export/import`), `fuzz_differential_peers` (`rmls ↔ OpenMLS`) | Curated seed replay in CI + 5h15m nightly corpus-growing [workflow](.github/workflows/fuzz-nightly.yml) (`-max_len=65536`) |

## Quickstart

```rust
use rand_core::CryptoRng;
use rmls::crypto::RustCryptoProvider;
use rmls::group::{Group, GroupConfig, ProcessedMessage};
use rmls::proposals::Proposal;
use rmls::types::{Capabilities, CipherSuite, Credential, Lifetime};

fn example(
    rng: &mut impl CryptoRng,
    now_secs: u64,
    alice_sig_seed: &[u8; 32],
    bob_sig_seed: &[u8; 32],
    storage_mac_key: &[u8; 32],
) {
    let suite = CipherSuite::Mls128XwingChacha20Poly1305Sha384MlDsa44;
    let caps = Capabilities::default_for_suite(suite);
    let lifetime = Lifetime { not_before: now_secs - 60, not_after: now_secs + 86_400 };

    // 1. Alice creates a group and Bob publishes a KeyPackage (using caller-managed identity seeds)
    let mut alice = Group::<RustCryptoProvider>::create(
        suite, b"group-1".to_vec(), Credential::Basic(b"alice".to_vec()),
        alice_sig_seed, caps.clone(), lifetime, vec![], vec![], GroupConfig::default(), rng,
    ).unwrap();
    let (bob_kp, bob_sec) = Group::<RustCryptoProvider>::create_key_package(
        suite, Credential::Basic(b"bob".to_vec()),
        bob_sig_seed, caps, lifetime, vec![], vec![], rng,
    ).unwrap();

    // 2. Alice commits adding Bob (inspect `staged` before merging!)
    let staged = alice.create_commit(
        vec![Proposal::Add(Box::new(bob_kp.clone()))],
        false, vec![], false, Some(now_secs), &|_| None, rng,
    ).unwrap();
    let welcome = staged.welcome.clone().unwrap();
    alice.merge_staged_commit(staged).unwrap();

    // 3. Bob joins and exchanges encrypted application messages
    let mut bob = Group::<RustCryptoProvider>::join_from_welcome_at(
        &welcome, &bob_kp, &bob_sec, None, Some(now_secs), GroupConfig::default(), &|_| None,
    ).unwrap();
    let wire = alice.create_application_message(b"hello pq mls", vec![], rng).unwrap();
    if let ProcessedMessage::Application { plaintext, .. } =
        bob.process_message(&wire, Some(now_secs), &|_| None).unwrap()
    {
        assert_eq!(plaintext, b"hello pq mls");
    }

    // 4. Persist & restore via Snapshot v2 (domain-separated HMAC + optional external AAD)
    let snap = bob.snapshot_with_aad(storage_mac_key, b"row-id-1").unwrap();
    let _bob_restored = Group::<RustCryptoProvider>::restore_with_aad(
        &snap, storage_mac_key, b"row-id-1", Some(b"group-1"), bob.revision(), 0,
    ).unwrap();
}
```

### Operational & Host Security Contracts
- **Snapshots are authenticated plaintext (`SecretBytes`), NOT encrypted at rest:** `storage_mac_key` + `aad` provide integrity and anti-rollback protection only. Hosts MUST encrypt `Group::snapshot*` and `StagedCommit::export` blobs with at-rest AEAD (e.g. OS keychain / SQLCipher / ChaCha20-Poly1305) before writing to untrusted storage, and commit snapshots atomically via `(epoch, revision)` CAS *before* transmitting encrypted messages on the network.
- **Snapshot trust boundary:** `Group::restore` / `restore_with_aad` rely on `storage_mac_key` as the integrity boundary and skip `O(N)` peer leaf signature verification for fast mobile wakes; use `restore_verified` / `restore_verified_with_aad` (and `StagedCommit::import_verified`) when importing an untrusted or migrated snapshot.
- **Authentication Service & lifecycle contracts:** Hosts MUST delete single-use `KeyPackageSecrets` upon join, verify `(committer_credential, committer_signature_key)` and `LeafChange` diffs before calling `merge_staged_commit`, hold speculative `join_by_external_commit` groups separate until DS confirmation, supply fresh unique `group_id`s and random `psk_nonce`s, and use `join_reinit_from_welcome` / `join_branch_from_welcome_with_epoch` for resumption joins.
- **Historical catch-up (`now_secs = None`):** Pass `Some(now_secs)` for live messages and `None` when replaying historical messages whose KeyPackage/LeafNode lifetimes have since expired (use `Group::expired_peer_leaves(now_secs)` to audit idle expired leaves).
- **Monotonic revision & evicted terminal snapshots:** Merging a self-removing Commit transitions `Group` to terminal `is_evicted()` and wipes all epoch/ratchet/signing secrets while retaining the last-known prior-epoch public `RatchetTree` (so `members()`, `member_count()`, and `export_ratchet_tree()` reflect that prior roster). Hosts may discard the evicted snapshot after recording `(group_id, revision)` to reclaim storage, and when an evicted member is re-added via Welcome, pass `Group::join_from_welcome_with_revision(..., prior_revision + 1, ...)` (or `ExternalCommitOptions::initial_revision` for external resyncs) so host rollback floors never regress.
- **Crash-safe Commit publish & out-of-band ratchet trees:** Call `StagedCommit::export(key, aad)` (which domain-separates its inner `next_group` MAC under `RMSC-NEXT-GROUP-V2`) before publishing a Commit over the network, and `StagedCommit::import(bytes, key, aad, padding)` on restart before calling `merge_staged_commit`. For large PQ groups distributing ratchet trees out-of-band, pass `CommitOptions { omit_welcome_ratchet_tree: true, .. }` to `Group::create_commit_with_options`, export the canonical tree via `StagedCommit::export_ratchet_tree()` (or `Group::export_ratchet_tree()`), and pass `Some(RatchetTree::decode_wire(&tree_bytes)?)` to `Group::join_from_welcome*`.
- **Host boundaries for `content_media_types` (§6.2.4) and `AppAck` (§6.1):** `rmls` validates and encodes `content_media_types` advertisements (`encode_media_type_list`) and `AppAck` ranges (`encode_app_ack` / `decode_app_ack`), while §6.2.4 application-payload media framing remains host-managed (`create_application_message` / `ProcessedMessage::Application` carry raw caller bytes). To obtain decrypted `PrivateMessage` sender-ratchet generations for current-epoch `AppAck` ranges, call `Group::process_message_detailed` (returning `ReceivedMessage { message, generation }`) and emit `Proposal::AppEphemeral { component_id: COMP_APP_ACK, data }`.
- **Standalone FIPS 204 ML-DSA-44 with context strings:** `rmls::crypto::{mldsa44_public_key_from_seed, mldsa44_sign_with_context, mldsa44_verify_with_context}` expose pure-Rust FIPS 204 ML-DSA-44 signing and verification with explicit domain-separation contexts (`ctx.len() <= 255`) for host hybrid identity proofs without adding extra crates.

## Running Verification Locally

```sh
# Fetch pinned IETF RFC 9420 test vectors
./scripts/fetch-vectors.sh

# Lint + unit tests + 460 IETF vectors + PQ KATs + 256 KiB stack + 500/1000 PQ scale
cargo clippy --locked --all-targets --features libcrux-pq -- -D warnings
cargo test --locked --release
cargo test --locked --release --features libcrux-pq

# Formal verification (Lean 4 + 6 mutants + 3 TLA+ models + 4 mutants + live trace + 15 Kani proofs)
./scripts/check-formal.sh

# Cross-implementation differential interop (set ZMLS_REPO=/path/to/zmls to also link zmls)
cargo run --locked --manifest-path interop/Cargo.toml --release

# Curated fuzz seed replay + coverage assertions (both backends)
./scripts/fuzz-replay.sh

# Adversarial dual-path reproducible build proof & zero leaked host paths
./scripts/verify-reproducible-build.sh
```

> **Note for downstream consumers:**
> - **256 KiB debug stacks:** Cargo ignores `[profile.dev.package.*]` in dependency manifests. To run `rmls` on 256 KiB stacks in **debug** builds, add `[profile.dev.package.ml-kem] opt-level = 2`, `[profile.dev.package.ml-dsa] opt-level = 2`, and (if using `libcrux-pq`) `[profile.dev.package.libcrux-ml-kem] opt-level = 2` to your workspace root `Cargo.toml` (release builds work with default settings).
> - **Published crate packaging:** `cargo package` excludes checkout-only external fixtures (`fixtures/ietf/`, `tests/ietf_vectors.rs`, `tests/fuzz_coverage_replay.rs`, `formal/`, `scripts/`) so published packages are deterministic and self-contained; run `./scripts/fetch-vectors.sh` and `./scripts/fuzz-replay.sh` from a source checkout.

## Security, Reproducibility & License

- **Reproducible builds & SLSA provenance:** see [docs/REPRODUCIBLE_BUILDS.md](docs/REPRODUCIBLE_BUILDS.md) for deterministic local, Docker/Podman, Nix, and `gh attestation verify` instructions.
- **Security disclosures:** see [SECURITY.md](SECURITY.md) for private vulnerability reporting and supported versions.
- **License:** licensed under the [MIT License](LICENSE).
