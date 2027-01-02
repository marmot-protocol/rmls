#!/usr/bin/env bash
# Fast deterministic fuzz seed corpus replay + explicit non-zero coverage assertions on both backends.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== Running rmls-fuzz library contract tests (RustCryptoProvider + LibcruxPqProvider) ==="
cargo test --locked --manifest-path fuzz/Cargo.toml --lib
cargo test --locked --manifest-path fuzz/Cargo.toml --lib --features libcrux-pq

echo "=== Replaying fuzz seed corpus + coverage assertions (RustCryptoProvider) ==="
cargo test --locked --release --test fuzz_coverage_replay

echo "=== Replaying fuzz seed corpus + coverage assertions (LibcruxPqProvider) ==="
cargo test --locked --release --features libcrux-pq --test fuzz_coverage_replay

TARGETS=(
    fuzz_wire_roundtrip
    fuzz_snapshot_roundtrip
    fuzz_stateful_group
    fuzz_differential_peers
    fuzz_stateful_protocol_fast
    fuzz_structured_wire
)

for b in rustcrypto libcrux-pq; do
    feat_args=()
    if [[ "$b" == "libcrux-pq" ]]; then
        feat_args=(--features libcrux-pq)
    fi
    for t in "${TARGETS[@]}"; do
        echo "=== libFuzzer seed replay target=$t backend=$b ==="
        cargo +nightly fuzz run --fuzz-dir fuzz ${feat_args[@]+"${feat_args[@]}"} "$t" "fuzz/corpus/$t" -- -runs=0
    done
    # Verify fast-mock stateful seeds also cross-replay cleanly against real-crypto fuzz_stateful_group
    echo "=== Cross-replaying fuzz_stateful_protocol_fast corpus in fuzz_stateful_group ($b) ==="
    cargo +nightly fuzz run --fuzz-dir fuzz ${feat_args[@]+"${feat_args[@]}"} \
        fuzz_stateful_group "fuzz/corpus/fuzz_stateful_protocol_fast" -- -runs=0
done

echo "ALL FUZZ REPLAY & COVERAGE CHECKS PASSED."
