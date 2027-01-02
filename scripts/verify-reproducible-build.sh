#!/usr/bin/env bash
# Adversarial dual-path reproducibility verifier and release auditor for rmls.
#
# Exports tracked HEAD source into two paths of different lengths, uses separate
# CARGO_HOME and CARGO_TARGET_DIR paths, differs TZ and LC_ALL, runs
# scripts/reproducible-build.sh in both, and asserts:
#   1. Byte-for-byte identical SHA-256 on every output artifact and SHA256SUMS.
#   2. Zero leaked host/checkout/user/build paths in any artifact (raw & unpacked).
#   3. Canonical tar/gzip headers in the .crate archive.
#
# Usage:
#   scripts/verify-reproducible-build.sh [--out <dir>] [--against <dir-or-SHA256SUMS>] [--crate-only]
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "$REPO_ROOT"

OUT_COPY=""
AGAINST=""
CRATE_ONLY=0
ALLOW_DIRTY=0

while [[ $# -gt 0 ]]; do
    case "$1" in
        --out)
            [[ $# -ge 2 ]] || { echo "FAIL: --out requires a directory argument" >&2; exit 2; }
            OUT_COPY="$2"
            shift 2
            ;;
        --against)
            [[ $# -ge 2 ]] || { echo "FAIL: --against requires a directory or SHA256SUMS file" >&2; exit 2; }
            AGAINST="$2"
            shift 2
            ;;
        --crate-only)
            CRATE_ONLY=1
            shift
            ;;
        --allow-dirty)
            ALLOW_DIRTY=1
            shift
            ;;
        -h|--help)
            sed -n '2,13p' "$0"
            exit 0
            ;;
        *)
            echo "FAIL: unknown argument: $1" >&2
            exit 2
            ;;
    esac
done

if ! git -C "$REPO_ROOT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    echo "FAIL: verify-reproducible-build.sh must be run from a git checkout of rmls" >&2
    exit 1
fi

if [[ "$ALLOW_DIRTY" -eq 0 ]]; then
    if ! git -C "$REPO_ROOT" diff --quiet HEAD || ! git -C "$REPO_ROOT" diff --cached --quiet; then
        echo "FAIL: tracked files have uncommitted changes; commit them first (verify-reproducible-build.sh builds HEAD) or pass --allow-dirty" >&2
        exit 1
    fi
fi

HEAD_SHA="$(git -C "$REPO_ROOT" rev-parse HEAD)"
EPOCH="${SOURCE_DATE_EPOCH:-$(git -C "$REPO_ROOT" log -1 --format=%ct)}"
HOST_CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}"
SYSROOT="$(rustc --print sysroot)"

# Keep all scratch/target work under $REPO_ROOT/target (NEVER /tmp).
mkdir -p "$REPO_ROOT/target"
SCRATCH="$(mktemp -d "$REPO_ROOT/target/repro-verify.XXXXXX")"
trap 'rm -rf "$SCRATCH"' EXIT

SRC_A="$SCRATCH/repro-src-a"
SRC_B="$SCRATCH/repro-longer-build-dir-b"
CARGO_A="$SCRATCH/repro-ch-a"
CARGO_B="$SCRATCH/repro-longer-cargo-home-b"
TARGET_A="$SCRATCH/repro-t-a"
TARGET_B="$SCRATCH/repro-longer-target-dir-b"
OUT_A="$SCRATCH/out-a"
OUT_B="$SCRATCH/out-b"

mkdir -p "$SRC_A" "$SRC_B" "$CARGO_A" "$CARGO_B" "$TARGET_A" "$TARGET_B" "$OUT_A" "$OUT_B"

echo "=== Adversarial Reproducibility Proof (HEAD=${HEAD_SHA}, SOURCE_DATE_EPOCH=${EPOCH}) ==="

# Export tracked HEAD source cleanly into two distinct path lengths.
git -C "$REPO_ROOT" archive HEAD | tar -xf - -C "$SRC_A"
git -C "$REPO_ROOT" archive HEAD | tar -xf - -C "$SRC_B"

# Populate two independent CARGO_HOME directories of different lengths.
if [[ "${RMLS_OFFLINE:-0}" == "1" ]]; then
    if [[ ! -d "$HOST_CARGO_HOME/registry" ]]; then
        echo "FAIL: RMLS_OFFLINE=1 set but $HOST_CARGO_HOME/registry does not exist" >&2
        exit 1
    fi
    cp -R "$HOST_CARGO_HOME/registry" "$CARGO_A/registry"
else
    CARGO_HOME="$CARGO_A" cargo fetch --locked --manifest-path "$SRC_A/Cargo.toml"
fi
cp -R "$CARGO_A/registry" "$CARGO_B/registry"

echo "--- Build A (short path, TZ=UTC, LC_ALL=C) ---"
(
    export SOURCE_DATE_EPOCH="$EPOCH"
    export CARGO_HOME="$CARGO_A"
    export CARGO_TARGET_DIR="$TARGET_A"
    export TZ="UTC"
    export LC_ALL="C"
    export LANG="C"
    export RMLS_OFFLINE=1
    "$SRC_A/scripts/reproducible-build.sh" "$OUT_A"
)

echo "--- Build B (longer path, separate CARGO_HOME, TZ=Pacific/Auckland, LC_ALL=en_US.UTF-8) ---"
(
    export SOURCE_DATE_EPOCH="$EPOCH"
    export CARGO_HOME="$CARGO_B"
    export CARGO_TARGET_DIR="$TARGET_B"
    export TZ="Pacific/Auckland"
    export LC_ALL="en_US.UTF-8"
    export LANG="en_US.UTF-8"
    export RMLS_OFFLINE=1
    "$SRC_B/scripts/reproducible-build.sh" "$OUT_B"
)

echo "--- Comparing Build A vs Build B byte-for-byte ---"
LIST_A="$(cd "$OUT_A" && LC_ALL=C ls -1)"
LIST_B="$(cd "$OUT_B" && LC_ALL=C ls -1)"
if [[ "$LIST_A" != "$LIST_B" ]]; then
    echo "FAIL: output file sets differ between Build A and Build B" >&2
    diff -u <(printf '%s\n' "$LIST_A") <(printf '%s\n' "$LIST_B") || true
    exit 1
fi

if ! cmp -s "$OUT_A/SHA256SUMS" "$OUT_B/SHA256SUMS"; then
    echo "FAIL: SHA256SUMS differs between Build A and Build B!" >&2
    diff -u "$OUT_A/SHA256SUMS" "$OUT_B/SHA256SUMS" || true
    exit 1
fi

while IFS= read -r fname; do
    if ! cmp -s "$OUT_A/$fname" "$OUT_B/$fname"; then
        echo "FAIL: artifact $fname differs byte-for-byte between Build A and Build B!" >&2
        exit 1
    fi
done <<< "$LIST_A"

# Verify SHA256SUMS matches the actual files in OUT_A.
(
    cd "$OUT_A"
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c SHA256SUMS
    else
        shasum -a 256 -c SHA256SUMS
    fi
)

echo "--- Scanning all artifacts for leaked host/build paths and canonical archive metadata ---"
python3 - "$OUT_A" "$EPOCH" "$HOME" "$REPO_ROOT" "$SCRATCH" "$HOST_CARGO_HOME" "${RUSTUP_HOME:-}" "$SYSROOT" <<'PY'
import gzip
import os
import sys
import tarfile

out_dir = sys.argv[1]
epoch = int(sys.argv[2])
home_dir, repo_root, scratch_dir = sys.argv[3], sys.argv[4], sys.argv[5]
other_paths = [p for p in sys.argv[6:] if p]

forbidden = [
    b"/Users/",
    b"/home/",
    b"/Volumes/",
    b"/private/var/",
    b"repro-src-a",
    b"repro-longer-build-dir-b",
    b"repro-ch-a",
    b"repro-longer-cargo-home-b",
    b"repro-t-a",
    b"repro-longer-target-dir-b",
    b"repro-verify.",
]

def add_path_needles(path: str, require_multi_segment: bool = False) -> None:
    for candidate in (path, os.path.realpath(path)):
        norm = candidate.rstrip("/")
        if not norm:
            continue
        segments = [s for s in norm.split("/") if s]
        if require_multi_segment and len(segments) < 2:
            continue
        needle = (norm + "/").encode("utf-8")
        if needle not in forbidden:
            forbidden.append(needle)

add_path_needles(home_dir)
add_path_needles(repo_root, require_multi_segment=True)
add_path_needles(scratch_dir)
for p in other_paths:
    add_path_needles(p)

def scan_bytes(label: str, data: bytes) -> list[str]:
    hits = []
    for needle in forbidden:
        if needle in data:
            hits.append(f"{label}: leaked {needle.decode('utf-8', errors='replace')!r}")
    return hits

errors = []
for name in sorted(os.listdir(out_dir)):
    if name == "SHA256SUMS":
        continue
    path = os.path.join(out_dir, name)
    with open(path, "rb") as f:
        raw = f.read()

    errors.extend(scan_bytes(name, raw))

    if name.endswith(".crate"):
        # Verify canonical gzip header: magic, method, no FNAME, zero mtime, Unix OS byte.
        if len(raw) < 10 or raw[0:2] != b"\x1f\x8b" or raw[2] != 8:
            errors.append(f"{name}: invalid gzip header")
        else:
            flags = raw[3]
            if flags & 0x08:
                errors.append(f"{name}: gzip header contains FNAME flag")
            if raw[4:8] != b"\x00\x00\x00\x00":
                errors.append(f"{name}: gzip header mtime is non-zero ({raw[4:8].hex()})")
            if raw[9] != 0x03:
                errors.append(f"{name}: gzip header OS byte is {raw[9]:#x}, expected 0x03")

        tar_bytes = gzip.decompress(raw)
        errors.extend(scan_bytes(f"{name}(decompressed)", tar_bytes))

        with tarfile.open(path, mode="r:gz") as tf:
            members = tf.getmembers()
            names = [m.name for m in members]
            if names != sorted(names, key=lambda s: s.encode("utf-8")):
                errors.append(f"{name}: tar members are not sorted in UTF-8 byte order")
            for m in members:
                if m.name.endswith("/.cargo_vcs_info.json") or m.name == ".cargo_vcs_info.json":
                    errors.append(f"{name}: unexpected .cargo_vcs_info.json in canonical crate")
                if m.uid != 0 or m.gid != 0 or m.uname != "" or m.gname != "":
                    errors.append(
                        f"{name}:{m.name}: non-canonical owner uid={m.uid} gid={m.gid} "
                        f"uname={m.uname!r} gname={m.gname!r}"
                    )
                if m.mtime != epoch:
                    errors.append(f"{name}:{m.name}: mtime={m.mtime}, expected {epoch}")
                if m.isdir() and m.mode != 0o755:
                    errors.append(f"{name}:{m.name}: dir mode={oct(m.mode)}, expected 0o755")
                elif m.isreg() and m.mode not in (0o644, 0o755):
                    errors.append(f"{name}:{m.name}: file mode={oct(m.mode)}, expected 0o644 or 0o755")
                elif m.issym() and m.mode != 0o777:
                    errors.append(f"{name}:{m.name}: symlink mode={oct(m.mode)}, expected 0o777")

if errors:
    for err in errors:
        print(f"FAIL: {err}", file=sys.stderr)
    sys.exit(1)

print("PASS: zero leaked host/build paths and canonical tar/gzip headers verified across all artifacts.")
PY

# Optional auditor comparison mode: --against <dir-or-SHA256SUMS>
if [[ -n "$AGAINST" ]]; then
    echo "--- Comparing rebuilt artifacts against ${AGAINST} ---"
    python3 - "$OUT_A" "$AGAINST" "$CRATE_ONLY" <<'PY'
import hashlib
import os
import re
import sys

rebuilt_dir, against_path, crate_only_str = sys.argv[1], sys.argv[2], sys.argv[3]
crate_only = crate_only_str == "1"

LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^/\s]+)$")

def parse_sums(path: str) -> dict[str, str]:
    sums = {}
    with open(path, "r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.rstrip("\r\n")
            if not line:
                continue
            m = LINE_RE.match(line)
            if not m:
                raise SystemExit(f"FAIL: malformed SHA256SUMS line {lineno} in {path}: {line!r}")
            digest, fname = m.group(1), m.group(2)
            if fname in (".", "..") or "/" in fname or "\\" in fname:
                raise SystemExit(f"FAIL: unsafe filename in {path}: {fname!r}")
            if fname in sums:
                raise SystemExit(f"FAIL: duplicate entry {fname!r} in {path}")
            sums[fname] = digest
    if not sums:
        raise SystemExit(f"FAIL: no entries found in {path}")
    return sums

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()

rebuilt = parse_sums(os.path.join(rebuilt_dir, "SHA256SUMS"))

if os.path.isfile(against_path):
    expected = parse_sums(against_path)
elif os.path.isdir(against_path):
    sums_file = os.path.join(against_path, "SHA256SUMS")
    if os.path.isfile(sums_file):
        expected = parse_sums(sums_file)
        # Also verify every present file in the directory matches its SHA256SUMS entry.
        for fname, exp_digest in expected.items():
            fpath = os.path.join(against_path, fname)
            if os.path.isfile(fpath):
                actual = sha256_file(fpath)
                if actual != exp_digest:
                    raise SystemExit(
                        f"FAIL: {fpath} does not match its own SHA256SUMS "
                        f"(expected {exp_digest}, got {actual})"
                    )
    else:
        expected = {}
        for fname in sorted(os.listdir(against_path)):
            if fname.endswith((".crate", ".rlib")):
                expected[fname] = sha256_file(os.path.join(against_path, fname))
        if not expected:
            raise SystemExit(f"FAIL: no SHA256SUMS or .crate/.rlib artifacts found in {against_path}")
else:
    raise SystemExit(f"FAIL: --against path does not exist: {against_path}")

if crate_only:
    expected = {k: v for k, v in expected.items() if k.endswith(".crate")}
    rebuilt_cmp = {k: v for k, v in rebuilt.items() if k.endswith(".crate")}
    if not expected:
        raise SystemExit("FAIL: --crate-only requested, but no .crate entry found in --against target")
else:
    rebuilt_cmp = rebuilt

mismatches = []
missing_from_rebuild = []
missing_from_expected = []

for fname, exp_digest in sorted(expected.items()):
    if fname not in rebuilt_cmp:
        missing_from_rebuild.append(fname)
    elif rebuilt_cmp[fname] != exp_digest:
        mismatches.append((fname, exp_digest, rebuilt_cmp[fname]))

for fname in sorted(rebuilt_cmp):
    if fname not in expected:
        missing_from_expected.append(fname)

if mismatches:
    for fname, exp, got in mismatches:
        print(f"FAIL: SHA-256 mismatch for {fname}:\n  expected: {exp}\n  rebuilt:  {got}", file=sys.stderr)
    sys.exit(1)

if missing_from_rebuild:
    print(f"FAIL: artifacts present in {against_path} were not produced on this host: {', '.join(missing_from_rebuild)}", file=sys.stderr)
    print("Hint: .rlib artifacts are target-specific; use docker/reproducible.Dockerfile for Linux x86_64/arm64 matching, or pass --crate-only to verify the .crate archive.", file=sys.stderr)
    sys.exit(1)

if missing_from_expected:
    print(f"FAIL: incomplete manifest in {against_path}; missing rebuilt artifact(s): {', '.join(missing_from_expected)}", file=sys.stderr)
    print("Hint: pass --crate-only to verify only the .crate entry.", file=sys.stderr)
    sys.exit(1)

print(f"PASS: all {len(expected)} expected artifact(s) match byte-for-byte against {against_path}.")
PY
fi

if [[ -n "$OUT_COPY" ]]; then
    mkdir -p "$OUT_COPY"
    cp "$OUT_A"/* "$OUT_COPY"/
    echo "=== Verified artifacts copied to ${OUT_COPY} ==="
fi

echo "PASS: adversarial dual-path reproducibility proof succeeded."
