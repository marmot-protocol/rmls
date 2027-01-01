#!/usr/bin/env bash
# Generate source-based LLVM coverage reports across rmls fuzz corpora using
# `cargo +nightly fuzz coverage` + `llvm-cov`, and highlight 0%-covered functions in `src/`.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "$REPO_ROOT"

TARGETS_STR="${TARGETS:-fuzz_wire_roundtrip fuzz_snapshot_roundtrip fuzz_stateful_protocol_fast fuzz_structured_wire}"
INCLUDE_LIVE="${INCLUDE_LIVE:-0}"
read -r -a TARGET_LIST <<< "$TARGETS_STR"

HOST_TRIPLE="$(rustc +nightly -vV | awk '/^host:/ { print $2 }')"
SYSROOT="$(rustc +nightly --print sysroot)"
LLVM_BIN="$SYSROOT/lib/rustlib/$HOST_TRIPLE/bin"

LLVM_COV="${LLVM_COV:-$LLVM_BIN/llvm-cov}"
LLVM_PROFDATA="${LLVM_PROFDATA:-$LLVM_BIN/llvm-profdata}"

if [[ ! -x "$LLVM_COV" || ! -x "$LLVM_PROFDATA" ]]; then
    if command -v llvm-cov >/dev/null 2>&1 && command -v llvm-profdata >/dev/null 2>&1; then
        LLVM_COV="$(command -v llvm-cov)"
        LLVM_PROFDATA="$(command -v llvm-profdata)"
    else
        echo "ERROR: llvm-cov / llvm-profdata not found." >&2
        echo "Install with: rustup +nightly component add llvm-tools" >&2
        exit 1
    fi
fi

COV_OUT="$REPO_ROOT/fuzz/target/coverage-report"
mkdir -p "$COV_OUT"
# Clean cargo-fuzz's untracked fuzz/coverage scratch dir on exit so git status stays clean.
trap 'rm -rf "$REPO_ROOT/fuzz/coverage"' EXIT

PROFDATA_FILES=()
OBJECT_ARGS=()

for t in "${TARGET_LIST[@]}"; do
    corpus_args=("$REPO_ROOT/fuzz/corpus/$t")
    if [[ "$INCLUDE_LIVE" == "1" && -d "$REPO_ROOT/fuzz/live-corpus/rustcrypto/$t" ]]; then
        corpus_args+=("$REPO_ROOT/fuzz/live-corpus/rustcrypto/$t")
    fi
    echo "=== Collecting coverage for $t ==="
    cargo +nightly fuzz coverage --fuzz-dir "$REPO_ROOT/fuzz" --target-dir "$REPO_ROOT/fuzz/target" \
        "$t" "${corpus_args[@]}"
    prof="$REPO_ROOT/fuzz/coverage/$t/coverage.profdata"
    bin="$REPO_ROOT/fuzz/target/$HOST_TRIPLE/coverage/$HOST_TRIPLE/release/$t"
    if [[ ! -x "$bin" ]]; then
        bin="$REPO_ROOT/target/$HOST_TRIPLE/coverage/$HOST_TRIPLE/release/$t"
    fi
    if [[ -f "$prof" && -x "$bin" ]]; then
        cp "$prof" "$COV_OUT/$t.profdata"
        PROFDATA_FILES+=("$COV_OUT/$t.profdata")
        OBJECT_ARGS+=(-object "$bin")
    else
        echo "WARN: expected profdata/binary missing for $t ($prof / $bin)" >&2
    fi
done

if [[ ${#PROFDATA_FILES[@]} -eq 0 ]]; then
    echo "ERROR: no coverage profiles collected." >&2
    exit 1
fi

MERGED_PROF="$COV_OUT/merged.profdata"
"$LLVM_PROFDATA" merge -sparse "${PROFDATA_FILES[@]}" -o "$MERGED_PROF"

# Drop leading `-object` on first binary (llvm-cov takes first binary positionally, rest via -object)
FIRST_BIN="${OBJECT_ARGS[1]}"
EXTRA_OBJECTS=("${OBJECT_ARGS[@]:2}")

echo ""
echo "=== Combined Fuzz Coverage Report (src/) ==="
"$LLVM_COV" report "$FIRST_BIN" ${EXTRA_OBJECTS[@]+"${EXTRA_OBJECTS[@]}"} \
    --instr-profile="$MERGED_PROF" \
    --ignore-filename-regex='(/.cargo/|/rustc/|/fuzz/|kani_proofs\.rs)' \
    "$REPO_ROOT/src"

echo ""
echo "=== Zero-Coverage Functions in src/ (excluding Debug/Display/tests/kani_proofs) ==="
"$LLVM_COV" report "$FIRST_BIN" ${EXTRA_OBJECTS[@]+"${EXTRA_OBJECTS[@]}"} \
    --instr-profile="$MERGED_PROF" \
    --show-functions \
    --ignore-filename-regex='(/.cargo/|/rustc/|/fuzz/|kani_proofs\.rs)' \
    "$REPO_ROOT/src" \
    | awk 'NF >= 10 && $4 == "0.00%" && $7 == "0.00%" && !/tests::|fmt3fmt|Display|Debug/' \
    | head -n 60 || true
