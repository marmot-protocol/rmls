#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if ! command -v cargo-mutants >/dev/null 2>&1; then
    echo "FAIL: cargo-mutants not installed. Install with: cargo install --locked cargo-mutants"
    exit 1
fi

# Default to min(8, half of logical CPUs) so builds stay fast without oversubscribing RAM/CPU.
if command -v sysctl >/dev/null 2>&1; then
    NCPUS="$(sysctl -n hw.ncpu 2>/dev/null || echo 4)"
elif command -v nproc >/dev/null 2>&1; then
    NCPUS="$(nproc 2>/dev/null || echo 4)"
else
    NCPUS=4
fi
DEFAULT_JOBS=$(( NCPUS / 2 ))
if [ "$DEFAULT_JOBS" -lt 1 ]; then
    DEFAULT_JOBS=1
elif [ "$DEFAULT_JOBS" -gt 8 ]; then
    DEFAULT_JOBS=8
fi

JOBS="${RMLS_MUTANTS_JOBS:-$DEFAULT_JOBS}"

# opt-level=1 + 16 codegen units compiles ~4x faster than full release while keeping test runtime <1s.
export CARGO_PROFILE_RELEASE_OPT_LEVEL="${CARGO_PROFILE_RELEASE_OPT_LEVEL:-1}"
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS="${CARGO_PROFILE_RELEASE_CODEGEN_UNITS:-16}"

exec cargo mutants --jobs "$JOBS" "$@"
