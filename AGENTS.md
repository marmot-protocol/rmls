# AGENTS.md — rmls

Repository-level rules and invariants for agents working on `rmls`.

## Hard Invariants

1. **`#![forbid(unsafe_code)]`** at crate root (`src/lib.rs`). Never add `unsafe` anywhere in the `rmls` library crate.
2. **Zero panics on untrusted input:** No `.unwrap()`, `.expect()`, unchecked slice indexing, or unchecked arithmetic on untrusted wire/snapshot bytes in `src/`.
3. **Zero proc-macros in `rmls`:** Never add `serde_derive`, `tls_codec`, `thiserror`, `zeroize_derive`, or any proc-macro crate to `rmls` library dependencies. Verify with `cargo tree -p rmls -e normal --prefix depth`.
4. **100% deterministic & Sans-I/O:** No sockets, threads, async runtimes, `SystemTime::now()`, `OsRng`, or `StorageProvider` traits in `rmls`. All entropy (`&mut impl CryptoRng`) and timestamps (`now_secs: u64`) are caller-supplied.
5. **Small-file discipline:** Keep `src/` to the ~14 planned modules (`codec.rs`, `types.rs`, `crypto.rs`, `hpke.rs`, `tree_math.rs`, `tree.rs`, `key_schedule.rs`, `secret_tree.rs`, `framing.rs`, `proposals.rs`, `commit.rs`, `extensions.rs`, `snapshot.rs`, `group.rs`) and keep each module concise (`<= ~800` lines).
6. **Workspace isolation:** Keep `interop/` and `fuzz/` as separate Cargo manifests (`exclude` or standalone) so their dependencies never leak into `rmls`.
7. **Terminology:** Use RFC 9420, `draft-ietf-mls-extensions-11`, `draft-ietf-mls-pq-ciphersuites-08`, and Marmot terminology. Never use "MIP" terminology.
8. **Dual crypto backend parity:** Every test, IETF vector, interop scenario, stack test, and fuzz replay must pass identically under default (`rustcrypto`) and `--features libcrux-pq`.
9. **Validate-first, mutate-last:** Every mutating method on `Group` validates all inputs, signatures, padding, extensions, and welcome construction before mutating live state. Specifically:
   - Reject `NonzeroPadding` *before* signature verification and sender ratchet advance (zero ratchet burn).
   - Construct `Welcome` *before* advancing local epoch state.
   - Reject own-ratchet skipped-slot requests and monotonic revision overflow.
10. **Secret hygiene & 256 KiB stack budget:** Wrap all secret keys/seeds/shared secrets in `ZeroizeOnDrop` non-`Copy` newtypes (`SecretBytes`). Box large PQ structures/workspaces so every suite (`0x0001`, `0x0003`, `0x0010`, `0x0020`) runs safely on a 256 KiB thread stack.
11. **Read-only neighbor repos:** Never modify sibling/neighbor repositories outside this workspace.
12. **Clean git tree:** Never commit `target/`, `fixtures/ietf/`, `fuzz/live-corpus/`, `fuzz/artifacts/`, or scratch dumps.
13. **Multi-model adversarial audit (Phase 5):** Before sign-off, run an independent 4-model read-only audit via `delegate_task` using **Claude Opus 5.6**, **GPT-6.3 Astra** (fallback **Claude Fable 5.2** / **Grok 4.7** only if Astra hits a false cyber-filter block), **Gemini 4 Neon (`thought_level: "xhigh"`)**, and **Gemini 4 Carbon** (`antigravity` provider), spanning protocol/TreeKEM/RFC conformance, crypto/secret-hygiene/stack-budget, formal models (Lean 4 + TLA+), and fuzzing/interop coverage.
