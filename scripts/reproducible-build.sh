#!/usr/bin/env bash
# Build bit-for-bit reproducible release artifacts for rmls:
#   - rmls-<version>.crate (normalized tar ordering/uid/gid/mtime + deterministic gzip header)
#   - librmls-<version>-<target>-default.rlib
#   - librmls-<version>-<target>-libcrux-pq.rlib
#   - SHA256SUMS
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
REPO_ROOT_LOGICAL="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

OUT_DIR="${1:-$REPO_ROOT/target/reproducible-dist}"
mkdir -p "$OUT_DIR"
OUT_DIR="$(cd "$OUT_DIR" && pwd -P)"

# Verify active rustc matches rust-toolchain.toml (fail closed on drift).
EXPECTED_TOOLCHAIN="$(sed -n 's/^channel *= *"\([^"]*\)"/\1/p' "$REPO_ROOT/rust-toolchain.toml" | head -n 1)"
if [[ -z "$EXPECTED_TOOLCHAIN" ]]; then
    echo "FAIL: could not parse toolchain channel from rust-toolchain.toml" >&2
    exit 1
fi
ACTUAL_RUSTC="$(rustc --version)"
if [[ "$ACTUAL_RUSTC" != "rustc ${EXPECTED_TOOLCHAIN} "* ]]; then
    echo "FAIL: active rustc does not match rust-toolchain.toml (${EXPECTED_TOOLCHAIN}): ${ACTUAL_RUSTC}" >&2
    exit 1
fi

# Derive SOURCE_DATE_EPOCH from git commit timestamp unless explicitly provided.
if [[ -z "${SOURCE_DATE_EPOCH:-}" ]]; then
    if git -C "$REPO_ROOT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
        SOURCE_DATE_EPOCH="$(git -C "$REPO_ROOT" log -1 --format=%ct)"
    else
        echo "FAIL: SOURCE_DATE_EPOCH is unset and $REPO_ROOT is not a git worktree" >&2
        exit 1
    fi
fi
if ! [[ "$SOURCE_DATE_EPOCH" =~ ^[0-9]+$ ]]; then
    echo "FAIL: SOURCE_DATE_EPOCH must be an unsigned integer, got: $SOURCE_DATE_EPOCH" >&2
    exit 1
fi

VERSION="$(sed -n 's/^version *= *"\([^"]*\)"/\1/p' "$REPO_ROOT/Cargo.toml" | head -n 1)"
if [[ -z "$VERSION" ]]; then
    echo "FAIL: could not parse package version from Cargo.toml" >&2
    exit 1
fi

TARGET="$(rustc -vV | awk '/^host: / {print $2}')"
if [[ -z "$TARGET" ]]; then
    echo "FAIL: could not determine rustc host target" >&2
    exit 1
fi

# Keep all scratch/target state under CARGO_TARGET_DIR or $REPO_ROOT/target (never /tmp).
WORK_TARGET="${CARGO_TARGET_DIR:-$REPO_ROOT/target/reproducible-build}"
mkdir -p "$WORK_TARGET"
WORK_TARGET_PHYS="$(cd "$WORK_TARGET" && pwd -P)"

CARGO_HOME_EFF="${CARGO_HOME:-$HOME/.cargo}"
mkdir -p "$CARGO_HOME_EFF"
CARGO_HOME_PHYS="$(cd "$CARGO_HOME_EFF" && pwd -P)"
SYSROOT="$(rustc --print sysroot)"
SYSROOT_PHYS="$(cd "$SYSROOT" && pwd -P)"
HOME_PHYS=""
if [[ -n "${HOME:-}" && -d "$HOME" ]]; then
    HOME_PHYS="$(cd "$HOME" && pwd -P)"
fi

# Neutralize ambient locale, timezone, and incremental build state.
export SOURCE_DATE_EPOCH
export TZ=UTC
export LC_ALL=C
export LANG=C
export CARGO_INCREMENTAL=0
export CARGO_TERM_COLOR=never
export ZERO_AR_DATE=1
unset RUSTFLAGS

OFFLINE_ARGS=()
if [[ "${RMLS_OFFLINE:-0}" == "1" ]]; then
    OFFLINE_ARGS+=(--offline)
fi

build_encoded_rustflags() {
    local target_dir_logical="$1"
    local target_dir_phys="$2"
    local sep=$'\037'
    local -a flags=()

    # Order from broadest prefix to most specific; rustc applies the last match.
    if [[ -n "${HOME:-}" ]]; then
        flags+=("--remap-path-prefix=${HOME}=/builder")
        if [[ -n "$HOME_PHYS" && "$HOME_PHYS" != "$HOME" ]]; then
            flags+=("--remap-path-prefix=${HOME_PHYS}=/builder")
        fi
    fi
    if [[ -n "${RUSTUP_HOME:-}" ]]; then
        flags+=("--remap-path-prefix=${RUSTUP_HOME}=/rustup")
        if [[ -d "${RUSTUP_HOME}" ]]; then
            local rustup_phys
            rustup_phys="$(cd "$RUSTUP_HOME" && pwd -P)"
            if [[ "$rustup_phys" != "$RUSTUP_HOME" ]]; then
                flags+=("--remap-path-prefix=${rustup_phys}=/rustup")
            fi
        fi
    fi
    flags+=("--remap-path-prefix=${SYSROOT}=/rustc")
    if [[ "$SYSROOT_PHYS" != "$SYSROOT" ]]; then
        flags+=("--remap-path-prefix=${SYSROOT_PHYS}=/rustc")
    fi
    flags+=("--remap-path-prefix=${CARGO_HOME_EFF}=/cargo")
    if [[ "$CARGO_HOME_PHYS" != "$CARGO_HOME_EFF" ]]; then
        flags+=("--remap-path-prefix=${CARGO_HOME_PHYS}=/cargo")
    fi
    if [[ -n "${RMLS_VENDOR_DIR:-}" ]]; then
        flags+=("--remap-path-prefix=${RMLS_VENDOR_DIR}=/cargo")
        if [[ -d "${RMLS_VENDOR_DIR}" ]]; then
            local vendor_phys
            vendor_phys="$(cd "$RMLS_VENDOR_DIR" && pwd -P)"
            if [[ "$vendor_phys" != "$RMLS_VENDOR_DIR" ]]; then
                flags+=("--remap-path-prefix=${vendor_phys}=/cargo")
            fi
        fi
    fi
    flags+=("--remap-path-prefix=${target_dir_logical}=/target")
    if [[ "$target_dir_phys" != "$target_dir_logical" ]]; then
        flags+=("--remap-path-prefix=${target_dir_phys}=/target")
    fi
    flags+=("--remap-path-prefix=${REPO_ROOT_LOGICAL}=/rmls")
    if [[ "$REPO_ROOT" != "$REPO_ROOT_LOGICAL" ]]; then
        flags+=("--remap-path-prefix=${REPO_ROOT}=/rmls")
    fi

    flags+=("-C" "symbol-mangling-version=v0")
    flags+=("-C" "codegen-units=1")
    flags+=("-C" "debuginfo=0")

    local IFS="$sep"
    printf '%s' "${flags[*]}"
}

echo "=== Reproducible Build: rmls ${VERSION} (${TARGET}, rustc ${EXPECTED_TOOLCHAIN}, SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH}) ==="

STAGE_DIR="$(mktemp -d "$WORK_TARGET/stage.XXXXXX")"
trap 'rm -rf "$STAGE_DIR"' EXIT

# 1. Build and canonicalize .crate source archive (OS- and VCS-independent).
PKG_TARGET="$WORK_TARGET/pkg"
cargo package --locked --no-verify ${OFFLINE_ARGS[@]+"${OFFLINE_ARGS[@]}"} --target-dir "$PKG_TARGET"
RAW_CRATE="$PKG_TARGET/package/rmls-${VERSION}.crate"
OUT_CRATE="$STAGE_DIR/rmls-${VERSION}.crate"

python3 - "$RAW_CRATE" "$OUT_CRATE" "$SOURCE_DATE_EPOCH" <<'PY'
import gzip
import io
import os
import sys
import tarfile

src_path, dst_path, epoch_str = sys.argv[1], sys.argv[2], sys.argv[3]
epoch = int(epoch_str)

tar_buf = io.BytesIO()
with tarfile.open(src_path, mode="r:gz") as tin:
    members = [
        m for m in tin.getmembers()
        if not m.name.endswith("/.cargo_vcs_info.json") and m.name != ".cargo_vcs_info.json"
    ]
    members.sort(key=lambda m: m.name.encode("utf-8"))

    with tarfile.open(fileobj=tar_buf, mode="w", format=tarfile.GNU_FORMAT) as tout:
        for m in members:
            info = tarfile.TarInfo(name=m.name)
            info.type = m.type
            info.uid = 0
            info.gid = 0
            info.uname = ""
            info.gname = ""
            info.mtime = epoch
            info.pax_headers = {}
            if m.isdir():
                info.mode = 0o755
                info.size = 0
                tout.addfile(info)
            elif m.isreg():
                info.mode = 0o755 if (m.mode & 0o111) else 0o644
                data = tin.extractfile(m).read()
                info.size = len(data)
                tout.addfile(info, io.BytesIO(data))
            elif m.issym():
                info.mode = 0o777
                info.linkname = m.linkname
                tout.addfile(info)
            else:
                raise RuntimeError(f"unsupported tar entry type in crate: {m.name} ({m.type!r})")

gz_buf = io.BytesIO()
with gzip.GzipFile(filename="", mode="wb", fileobj=gz_buf, compresslevel=9, mtime=0) as gz:
    gz.write(tar_buf.getvalue())

gz_bytes = bytearray(gz_buf.getvalue())
# Force canonical gzip OS byte (offset 9) to 0x03 (Unix) for cross-OS bit identity.
gz_bytes[9] = 0x03

tmp_path = dst_path + ".tmp"
with open(tmp_path, "wb") as f:
    f.write(gz_bytes)
os.replace(tmp_path, dst_path)
PY

# 2. Build deterministic release library: default (RustCrypto) backend.
DEFAULT_TARGET="$WORK_TARGET/default"
mkdir -p "$DEFAULT_TARGET"
DEFAULT_TARGET_PHYS="$(cd "$DEFAULT_TARGET" && pwd -P)"
CARGO_ENCODED_RUSTFLAGS="$(build_encoded_rustflags "$DEFAULT_TARGET" "$DEFAULT_TARGET_PHYS")" \
    cargo build --locked --release --lib ${OFFLINE_ARGS[@]+"${OFFLINE_ARGS[@]}"} --target-dir "$DEFAULT_TARGET"
OUT_RLIB_DEFAULT="$STAGE_DIR/librmls-${VERSION}-${TARGET}-default.rlib"
cp "$DEFAULT_TARGET/release/librmls.rlib" "$OUT_RLIB_DEFAULT"

# 3. Build deterministic release library: libcrux-pq backend.
LIBCRUX_TARGET="$WORK_TARGET/libcrux-pq"
mkdir -p "$LIBCRUX_TARGET"
LIBCRUX_TARGET_PHYS="$(cd "$LIBCRUX_TARGET" && pwd -P)"
CARGO_ENCODED_RUSTFLAGS="$(build_encoded_rustflags "$LIBCRUX_TARGET" "$LIBCRUX_TARGET_PHYS")" \
    cargo build --locked --release --lib --features libcrux-pq ${OFFLINE_ARGS[@]+"${OFFLINE_ARGS[@]}"} --target-dir "$LIBCRUX_TARGET"
OUT_RLIB_LIBCRUX="$STAGE_DIR/librmls-${VERSION}-${TARGET}-libcrux-pq.rlib"
cp "$LIBCRUX_TARGET/release/librmls.rlib" "$OUT_RLIB_LIBCRUX"

# 4. Emit sorted SHA256SUMS alongside the artifacts, then publish atomically to OUT_DIR.
sha256_file() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1"
    else
        shasum -a 256 "$1"
    fi
}

(
    cd "$STAGE_DIR"
    rm -f SHA256SUMS.tmp
    for artifact in \
        "librmls-${VERSION}-${TARGET}-default.rlib" \
        "librmls-${VERSION}-${TARGET}-libcrux-pq.rlib" \
        "rmls-${VERSION}.crate"; do
        sha256_file "$artifact" >> SHA256SUMS.tmp
    done
    mv SHA256SUMS.tmp SHA256SUMS
)

for f in \
    "librmls-${VERSION}-${TARGET}-default.rlib" \
    "librmls-${VERSION}-${TARGET}-libcrux-pq.rlib" \
    "rmls-${VERSION}.crate" \
    "SHA256SUMS"; do
    mv "$STAGE_DIR/$f" "$OUT_DIR/$f"
done

echo "=== SHA256SUMS (${OUT_DIR}/SHA256SUMS) ==="
cat "$OUT_DIR/SHA256SUMS"
