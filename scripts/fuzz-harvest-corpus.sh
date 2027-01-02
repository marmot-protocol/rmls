#!/usr/bin/env bash
# Harvest valid MLS wire messages, Welcomes, GroupInfos, KeyPackages, RatchetTrees,
# Snapshots, StagedCommits, IETF vector blobs (if available), and curated stateful/structured
# seeds, then minimize with `cargo +nightly fuzz cmin` and merge new coverage into `fuzz/corpus/`.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "$REPO_ROOT"

FETCH_VECTORS="${FETCH_VECTORS:-1}"
STAGE_DIR="$REPO_ROOT/fuzz/live-corpus/harvest"

if [[ "$FETCH_VECTORS" == "1" && ! -d "$REPO_ROOT/fixtures/ietf" ]]; then
    echo "=== Fetching IETF MLS test vectors for corpus harvesting ==="
    ./scripts/fetch-vectors.sh || echo "WARN: fetch-vectors.sh failed; continuing with live protocol harvesting only."
fi

rm -rf "$STAGE_DIR"
mkdir -p "$STAGE_DIR"

echo "=== Running harvest_corpus example ==="
cargo run --locked --manifest-path "$REPO_ROOT/fuzz/Cargo.toml" --release --example harvest_corpus -- "$STAGE_DIR"

# Mirror existing real-crypto stateful regression seeds into fast stateful harvest staging
if [[ -d "$REPO_ROOT/fuzz/corpus/fuzz_stateful_group" ]]; then
    mkdir -p "$STAGE_DIR/fuzz_stateful_protocol_fast"
    cp -n "$REPO_ROOT/fuzz/corpus/fuzz_stateful_group/"* "$STAGE_DIR/fuzz_stateful_protocol_fast/" 2>/dev/null || true
fi

HARVEST_TARGETS=(
    fuzz_wire_roundtrip
    fuzz_snapshot_roundtrip
    fuzz_stateful_protocol_fast
    fuzz_structured_wire
)

for t in "${HARVEST_TARGETS[@]}"; do
    src_dir="$STAGE_DIR/$t"
    dst_dir="$REPO_ROOT/fuzz/corpus/$t"
    mkdir -p "$dst_dir"
    if [[ ! -d "$src_dir" ]] || [[ -z "$(ls -A "$src_dir" 2>/dev/null)" ]]; then
        continue
    fi
    before_count="$(find "$dst_dir" -maxdepth 1 -type f | wc -l | tr -d ' ')"
    staged_count="$(find "$src_dir" -maxdepth 1 -type f | wc -l | tr -d ' ')"
    echo "=== Minimizing harvested corpus for $t ($staged_count staged, $before_count existing) ==="
    cargo +nightly fuzz cmin --fuzz-dir "$REPO_ROOT/fuzz" "$t" "$src_dir" -- -max_len=65536
    min_count="$(find "$src_dir" -maxdepth 1 -type f | wc -l | tr -d ' ')"
    echo "=== Merging coverage-increasing seeds into fuzz/corpus/$t ($min_count after cmin) ==="
    cargo +nightly fuzz run --fuzz-dir "$REPO_ROOT/fuzz" "$t" "$dst_dir" "$src_dir" -- \
        -merge=1 -max_len=65536
    after_count="$(find "$dst_dir" -maxdepth 1 -type f | wc -l | tr -d ' ')"
    echo "    $t: $before_count -> $after_count seeds in fuzz/corpus/$t"
    if [[ "$after_count" -eq 0 ]]; then
        echo "ERROR: fuzz/corpus/$t is empty after harvest/cmin (check fuzz/artifacts/$t for crashes)" >&2
        exit 1
    fi
done

echo "=== Cross-merging minimized fast stateful seeds into real-crypto fuzz_stateful_group ==="
mkdir -p "$REPO_ROOT/fuzz/corpus/fuzz_stateful_group"
cargo +nightly fuzz run --fuzz-dir "$REPO_ROOT/fuzz" fuzz_stateful_group \
    "$REPO_ROOT/fuzz/corpus/fuzz_stateful_group" \
    "$REPO_ROOT/fuzz/corpus/fuzz_stateful_protocol_fast" -- \
    -merge=1 -max_len=65536

rm -rf "$STAGE_DIR"
echo "CORPUS HARVEST & MINIMIZATION COMPLETE."
