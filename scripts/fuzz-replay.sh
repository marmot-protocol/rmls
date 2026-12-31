#!/usr/bin/env bash
# Fast deterministic fuzz seed corpus replay + explicit non-zero coverage assertions on both backends.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== Replaying fuzz seed corpus + coverage assertions (RustCryptoProvider) ==="
cargo test --release --test fuzz_coverage_replay

echo "=== Replaying fuzz seed corpus + coverage assertions (LibcruxPqProvider) ==="
cargo test --release --features libcrux-pq --test fuzz_coverage_replay

TARGETS=(fuzz_wire_roundtrip fuzz_snapshot_roundtrip fuzz_stateful_group fuzz_differential_peers)
for b in rustcrypto libcrux-pq; do
    feat_args=()
    if [[ "$b" == "libcrux-pq" ]]; then
        feat_args=(--features libcrux-pq)
    fi
    for t in "${TARGETS[@]}"; do
        echo "=== libFuzzer seed replay target=$t backend=$b ==="
        cargo +nightly fuzz run --fuzz-dir fuzz ${feat_args[@]+"${feat_args[@]}"} "$t" "fuzz/corpus/$t" -- -runs=0
    done
done

echo "ALL FUZZ REPLAY & COVERAGE CHECKS PASSED."
