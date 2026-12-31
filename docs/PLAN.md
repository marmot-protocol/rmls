# rmls Architecture & Implementation Plan

## Module Map (`src/`, 14 modules)

1. `codec.rs` — Hand-written bounded TLS wire `Reader` / `Writer` (RFC 9420 §2.1 varints, fixed/variable vectors, overflow-safe length bounds, `peek_wire_header` support).
2. `types.rs` — Core RFC 9420 & draft-11 data types (`CipherSuite`, `ProtocolVersion`, `WireFormat`, `ContentType`, `Sender`, `Credential`, `Capabilities`, `Lifetime`, `Extension`, `LeafNode`, `ParentNode`, `KeyPackage`, `GroupContext`, `GroupInfo`, `Welcome`, `WireHeader`, `Error`, `SecretBytes`).
3. `crypto.rs` — Static-dispatch `CryptoProvider` trait (~12 methods), `RustCryptoProvider` (default pure Rust), and `LibcruxPqProvider` (`--features libcrux-pq`), plus `ZeroizeOnDrop` secret wrappers and constant-time comparisons.
4. `hpke.rs` — RFC 9180 HPKE Base mode (`SetupBaseS`, `SetupBaseR`, `SealBase`, `OpenBase`, `EncryptWithLabel`, `DecryptWithLabel`) for DHKEM(X25519, HKDF-SHA256) and X-Wing (`0x647a`, ML-KEM-768 + X25519, `draft-connolly-cfrg-xwing-kem`).
5. `tree_math.rs` — Pure RFC 9420 Appendix C left-balanced binary tree math (`node_width`, `level`, `is_leaf`, `left`, `right`, `parent`, `sibling`, `root`, `direct_path`, `copath`, `common_ancestor`, `leaf_count`, `leaf_to_node`, `node_to_leaf`). Formally proved in `formal/lean/TreeMath.lean`.
6. `tree.rs` — Ratchet tree representation, resolution, `tree_hash`, `parent_hash`, `Tree::decode` / `Tree::encode`, §12.1.3 ghost-parent truncation & empty-right-half rejection, TreeKEM encryption/decryption, leaf/parent validation.
7. `key_schedule.rs` — RFC 9420 §8 epoch key schedule (`joiner_secret`, `welcome_secret`, `epoch_secret`, `sender_data_secret`, `encryption_secret`, `exporter_secret`, `epoch_authenticator`, `membership_key`, `resumption_psk`, `init_secret`, `external_secret`), PSK secret derivation, transcript hashes, confirmation & membership tags.
8. `secret_tree.rs` — RFC 9420 §9 secret tree derivation, handshake/application ratchets, forward-secrecy ratchet advancement, bounded skipped-key cache, own-ratchet skipped-slot refusal, non-burning peek/commit flow.
9. `framing.rs` — `MLSMessage`, `PublicMessage`, `PrivateMessage`, `FramedContent`, `AuthenticatedContent`, `SenderData` encryption/decryption, `peek_wire_header`, `NonzeroPadding` pre-verification rejection, SafeAAD framing enforcement.
10. `proposals.rs` — RFC 9420 + draft-11 proposals (`Add`, `Update`, `Remove`, `PreSharedKey`, `ReInit`, `ExternalInit`, `GroupContextExtensions`, `AppDataUpdate`, `AppEphemeral`, `SelfRemove`), proposal validation, `ProposalRef`, pending queue, epoch-bound `SelfRemove` retention.
11. `commit.rs` — Commit creation (`create_commit`, `create_private_commit`), external commit (`join_by_external_commit`), `ReInit` & `Branch` commit creation, Welcome construction before local state mutation, staged commit validation & application.
12. `extensions.rs` — `draft-ietf-mls-extensions-11` (`AppDataDictionary` ext 6, `app_components` 1, `safe_aad` 2, `content_media_types` 3, `last_resort_key_package` 4, `app_ack` 5, legacy `last_resort` ext `0x000a`), two-epoch `RequiredComponent` checks, GREASE / `0x0000` rejection everywhere, SafeAAD & AppAck validation at all sites.
13. `snapshot.rs` — Single canonical versioned binary `Snapshot` v2 with domain-separated HMAC-SHA256 + external AAD binding, compact past-epoch state (`PastEpochState`), single-pass exact-pre-sized `SecretWriter`, explicit `0x8000` critical vs optional TLV tag handling, monotonic revision & group-ID binding, and crash-safe `StagedCommit::export/import` (`RMSC`).
14. `group.rs` — Atomic `Group<P: CryptoProvider>` state machine, `StagedCommit`, `ProcessedMessage`, `GroupConfig`, past-epoch retention, credential/key-change inspection (`LeafChange`), and terminal `Evicted` state.

## Milestones

- **Phase 0:** Toolchain probe, docs, clean crate skeleton.
- **Phase 1:** `codec`, `types`, `crypto`, `hpke`, `tree_math`, `tree`, `key_schedule`, `secret_tree` + Lean 4 proofs + TLA+ / TLC model + 460/460 IETF vectors on both backends.
- **Phase 2:** `framing`, `proposals`, `commit`, `extensions`, `snapshot`, `group` + all mandatory audit regression tests + 256 KiB stack test + zeroize checks + TLA+ live trace validation.
- **Phase 3:** 4-way differential interop (`rmls` ↔ `OpenMLS` ↔ `mls-rs` ↔ `zmls`) across all 4 suites and both backends.
- **Phase 4:** Persistent coverage-guided `cargo-fuzz` harness (4 targets), seed corpus, campaign/replay scripts, nightly workflow, initial campaign run.
- **Phase 5:** 4-model independent cross-model read-only adversarial audit via `delegate_task` — **Claude Opus 5.6**, **GPT-6.3 Astra** (fallback **Claude Fable 5.2** / **Grok 4.7** only if Astra hits a false cyber-filter block), **Gemini 4 Neon (`thought_level: "xhigh"`)**, and **Gemini 4 Carbon** (`antigravity` provider) — covering protocol/TreeKEM/RFC conformance, crypto/secret-hygiene/stack-budget, formal models (Lean 4 + TLA+), and fuzzing/interop coverage. Resolve every CRITICAL/HIGH/MEDIUM finding and re-verify all gates.
