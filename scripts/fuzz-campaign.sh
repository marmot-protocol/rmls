#!/usr/bin/env bash
# Coverage-guided persistent libFuzzer + ASan campaign across all 4 targets and both crypto backends.
set -euo pipefail
cd "$(dirname "$0")/.."

DURATION="${DURATION:-20}"
BACKEND="${BACKEND:-both}" # rustcrypto | libcrux-pq | both
TARGETS=(fuzz_wire_roundtrip fuzz_snapshot_roundtrip fuzz_stateful_group fuzz_differential_peers)

run_backend() {
    local b="$1"
    local feat_args=()
    if [[ "$b" == "libcrux-pq" ]]; then
        feat_args=(--features libcrux-pq)
    fi
    for t in "${TARGETS[@]}"; do
        local seed_dir="fuzz/corpus/$t"
        local live_dir="fuzz/live-corpus/$b/$t"
        mkdir -p "$seed_dir" "$live_dir"
        echo "=== Fuzzing target=$t backend=$b duration=${DURATION}s ==="
        cargo +nightly fuzz run --fuzz-dir fuzz ${feat_args[@]+"${feat_args[@]}"} "$t" "$live_dir" "$seed_dir" -- \
            -max_len=65536 -max_total_time="$DURATION" -print_final_stats=1
    done
}

case "$BACKEND" in
    rustcrypto) run_backend rustcrypto ;;
    libcrux-pq) run_backend libcrux-pq ;;
    both)
        run_backend rustcrypto
        run_backend libcrux-pq
        ;;
    *) echo "Unknown BACKEND=$BACKEND (expected rustcrypto|libcrux-pq|both)" >&2; exit 1 ;;
esac

echo "FUZZ CAMPAIGN COMPLETED CLEANLY."
