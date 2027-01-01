#!/usr/bin/env bash
# Parallel local multi-worker coverage-guided libFuzzer + ASan campaign across rmls targets.
# Tuned for Apple Silicon Macs; writes live corpora to `fuzz/live-corpus/` (gitignored) and
# supports minimizing (`cargo fuzz cmin`) + merging coverage-increasing seeds into `fuzz/corpus/`.
#
# Examples:
#   # Quick smoke campaign (20s per target, both backends):
#   DURATION=20 ./scripts/fuzz-campaign.sh
#
#   # 2-hour local multi-core campaign on fast stateful + structured wire + wire/snapshot, then merge:
#   ./scripts/fuzz-campaign.sh --duration 1800 --workers 6 --backend rustcrypto \
#       --targets "fuzz_stateful_protocol_fast fuzz_structured_wire fuzz_wire_roundtrip fuzz_snapshot_roundtrip" --merge
#
#   # Minimize & merge an existing live-corpus into git-tracked fuzz/corpus/ without running more fuzzing:
#   ./scripts/fuzz-campaign.sh --merge-only
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "$REPO_ROOT"

default_workers() {
    if [[ "$(uname -s)" == "Darwin" ]]; then
        # Prefer Apple Silicon performance cores so ASan workers do not thrash E-cores or RAM.
        local pcores
        pcores="$(sysctl -n hw.perflevel0.physicalcpu 2>/dev/null || true)"
        if [[ -n "$pcores" && "$pcores" -ge 1 ]]; then
            echo "$pcores"
            return
        fi
        local ncpu
        ncpu="$(sysctl -n hw.ncpu 2>/dev/null || echo 4)"
        echo $(( ncpu > 2 ? ncpu / 2 : 1 ))
    else
        local ncpu
        ncpu="$(nproc 2>/dev/null || echo 4)"
        echo $(( ncpu > 2 ? ncpu / 2 : 1 ))
    fi
}

DURATION="${DURATION:-20}"
BACKEND="${BACKEND:-both}" # rustcrypto | libcrux-pq | both
WORKERS="${WORKERS:-$(default_workers)}"
JOBS="${JOBS:-$WORKERS}"
MAX_LEN="${MAX_LEN:-65536}"
SANITIZER="${SANITIZER:-address}" # address | none
MERGE="${MERGE:-0}"
MERGE_ONLY=0
TARGETS_STR="${TARGETS:-fuzz_stateful_protocol_fast fuzz_structured_wire fuzz_wire_roundtrip fuzz_snapshot_roundtrip fuzz_stateful_group fuzz_differential_peers}"

usage() {
    cat <<'EOF'
Usage: ./scripts/fuzz-campaign.sh [OPTIONS]

Options:
  --duration <secs>     Seconds per target per backend (env: DURATION, default: 20)
  --workers <n>         Parallel libFuzzer worker processes (env: WORKERS, default: P-cores)
  --jobs <n>            Total libFuzzer jobs (env: JOBS, default: WORKERS)
  --backend <mode>      rustcrypto | libcrux-pq | both (env: BACKEND, default: both)
  --sanitizer <mode>    address | none (env: SANITIZER, default: address; none keeps -a overflow/debug checks enabled while skipping ASan allocator unwinding)
  --targets "<list>"    Space-separated target list (env: TARGETS)
  --max-len <bytes>     libFuzzer -max_len (env: MAX_LEN, default: 65536)
  --merge               After fuzzing, cmin live-corpus and -merge=1 new coverage into fuzz/corpus/
  --merge-only          Skip fuzzing; only cmin & merge existing fuzz/live-corpus/ into fuzz/corpus/
  -h, --help            Show this help
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --duration) DURATION="$2"; shift 2 ;;
        --workers) WORKERS="$2"; JOBS="${2}"; shift 2 ;;
        --jobs) JOBS="$2"; shift 2 ;;
        --backend) BACKEND="$2"; shift 2 ;;
        --sanitizer) SANITIZER="$2"; shift 2 ;;
        --targets) TARGETS_STR="$2"; shift 2 ;;
        --max-len) MAX_LEN="$2"; shift 2 ;;
        --merge) MERGE=1; shift ;;
        --merge-only) MERGE=1; MERGE_ONLY=1; shift ;;
        -h|--help) usage; exit 0 ;;
        *) echo "Unknown option: $1" >&2; usage >&2; exit 1 ;;
    esac
done

read -r -a TARGET_LIST <<< "$TARGETS_STR"

run_backend() {
    local b="$1"
    local feat_args=()
    if [[ "$b" == "libcrux-pq" ]]; then
        feat_args=(--features libcrux-pq)
    fi
    for t in "${TARGET_LIST[@]}"; do
        # FastMockCryptoProvider is backend-independent; skip redundant libcrux-pq run when BACKEND=both.
        if [[ "$t" == "fuzz_stateful_protocol_fast" && "$b" == "libcrux-pq" && "$BACKEND" == "both" ]]; then
            continue
        fi
        local seed_dir="$REPO_ROOT/fuzz/corpus/$t"
        local live_dir="$REPO_ROOT/fuzz/live-corpus/$b/$t"
        local log_dir="$REPO_ROOT/fuzz/live-corpus/logs/$b/$t"
        mkdir -p "$seed_dir" "$live_dir" "$log_dir"
        echo "=== Fuzzing target=$t backend=$b sanitizer=$SANITIZER duration=${DURATION}s workers=$WORKERS jobs=$JOBS ==="
        local san_args=(-s "$SANITIZER")
        if [[ "$SANITIZER" == "none" ]]; then
            # Keep -a (debug assertions & arithmetic overflow checks) enabled while removing ASan unwinding overhead.
            san_args+=(-a)
        fi
        local worker_args=()
        if [[ "$WORKERS" -gt 1 || "$JOBS" -gt 1 ]]; then
            worker_args=(-jobs="$JOBS" -workers="$WORKERS")
        fi
        # Run from log_dir so libFuzzer's fuzz-*.log files never pollute the repository root.
        (
            cd "$log_dir"
            cargo +nightly fuzz run --fuzz-dir "$REPO_ROOT/fuzz" "${san_args[@]}" ${feat_args[@]+"${feat_args[@]}"} \
                "$t" "$live_dir" "$seed_dir" -- \
                -max_len="$MAX_LEN" -max_total_time="$DURATION" -print_final_stats=1 \
                ${worker_args[@]+"${worker_args[@]}"}
        )
    done
}

merge_live_corpora() {
    echo "=== Minimizing & merging live-corpus into git-tracked fuzz/corpus/ ==="
    for t in "${TARGET_LIST[@]}"; do
        local seed_dir="$REPO_ROOT/fuzz/corpus/$t"
        mkdir -p "$seed_dir"
        for b in rustcrypto libcrux-pq; do
            local d="$REPO_ROOT/fuzz/live-corpus/$b/$t"
            if [[ -d "$d" ]] && [[ -n "$(ls -A "$d" 2>/dev/null)" ]]; then
                local feat_args=()
                if [[ "$b" == "libcrux-pq" ]]; then
                    feat_args=(--features libcrux-pq)
                fi
                echo "  cmin & merge: target=$t backend=$b"
                cargo +nightly fuzz cmin --fuzz-dir "$REPO_ROOT/fuzz" ${feat_args[@]+"${feat_args[@]}"} \
                    "$t" "$d" -- -max_len="$MAX_LEN" || true
                local before_n after_n
                before_n="$(find "$seed_dir" -maxdepth 1 -type f | wc -l | tr -d ' ')"
                cargo +nightly fuzz run --fuzz-dir "$REPO_ROOT/fuzz" ${feat_args[@]+"${feat_args[@]}"} \
                    "$t" "$seed_dir" "$d" -- -merge=1 -max_len="$MAX_LEN"
                after_n="$(find "$seed_dir" -maxdepth 1 -type f | wc -l | tr -d ' ')"
                echo "  merged $t ($b): $before_n -> $after_n seeds in fuzz/corpus/$t"
            fi
        done
    done

    # Cross-replay fast stateful corpus into real-crypto fuzz_stateful_group so fast runs enrich it too.
    if [[ -d "$REPO_ROOT/fuzz/corpus/fuzz_stateful_protocol_fast" ]] && \
       [[ -n "$(ls -A "$REPO_ROOT/fuzz/corpus/fuzz_stateful_protocol_fast" 2>/dev/null)" ]]; then
        echo "=== Cross-merging fuzz_stateful_protocol_fast seeds into real-crypto fuzz_stateful_group ==="
        mkdir -p "$REPO_ROOT/fuzz/corpus/fuzz_stateful_group"
        cargo +nightly fuzz run --fuzz-dir "$REPO_ROOT/fuzz" fuzz_stateful_group \
            "$REPO_ROOT/fuzz/corpus/fuzz_stateful_group" \
            "$REPO_ROOT/fuzz/corpus/fuzz_stateful_protocol_fast" -- \
            -merge=1 -max_len="$MAX_LEN"
    fi
}

if [[ "$MERGE_ONLY" == "0" ]]; then
    case "$BACKEND" in
        rustcrypto) run_backend rustcrypto ;;
        libcrux-pq) run_backend libcrux-pq ;;
        both)
            run_backend rustcrypto
            run_backend libcrux-pq
            ;;
        *) echo "Unknown BACKEND=$BACKEND (expected rustcrypto|libcrux-pq|both)" >&2; exit 1 ;;
    esac
fi

if [[ "$MERGE" == "1" ]]; then
    merge_live_corpora
fi

echo "FUZZ CAMPAIGN COMPLETED CLEANLY."
