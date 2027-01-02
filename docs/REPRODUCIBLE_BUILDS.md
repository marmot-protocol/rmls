# Reproducible & Verifiable Builds

`rmls` supports bit-for-bit reproducible builds and keyless GitHub/SLSA build provenance attestations so independent auditors can verify that published `.crate` archives and release `.rlib` libraries correspond exactly to a signed source commit.

## What Is Guaranteed

1. **Pinned inputs:**
   - Rust toolchain is pinned in [`rust-toolchain.toml`](../rust-toolchain.toml) (`1.101.0`, with `rustfmt` and `clippy`) and enforced in sync across CI, audit, and Docker definitions (while MSRV and nightly fuzz jobs explicitly set `RUSTUP_TOOLCHAIN`).
   - All Rust dependencies are pinned in [`Cargo.lock`](../Cargo.lock) and built with `--locked`.
   - Every GitHub Action in `.github/workflows/` is pinned to a full 40-character commit SHA with least-privilege `permissions`.
2. **Deterministic outputs (`scripts/reproducible-build.sh`):**
   - `rmls-<version>.crate`: canonical tar entry ordering (UTF-8 byte sort), `uid=0`/`gid=0`, empty `uname`/`gname`, `mtime=$SOURCE_DATE_EPOCH`, normalized permissions (`0755` for dirs/executables, `0644` for regular files), stripped `.cargo_vcs_info.json` (for VCS-independent bit identity across git checkouts, source tarballs, Docker, and Nix), and deterministic `zlib` level-9 gzip header (`mtime=0`, no `FNAME`, OS byte `0x03`). Verified byte-for-bit identical across macOS arm64, Debian Linux, and Ubuntu Linux; use the pinned OCI container below if a host links a different zlib implementation (e.g. `zlib-ng`).
   - `librmls-<version>-<target>-default.rlib` and `librmls-<version>-<target>-libcrux-pq.rlib`: compiled with `CARGO_INCREMENTAL=0`, `-C symbol-mangling-version=v0`, `-C codegen-units=1`, `-C debuginfo=0`, `TZ=UTC`, `LC_ALL=C`, and exhaustive `--remap-path-prefix` rules so zero checkout, `$HOME`, `CARGO_HOME`, `RUSTUP_HOME`, sysroot, or target paths leak into compiled artifacts. **Bit-for-bit reproducible for the same target triple, dependency source layout, and pinned Rust toolchain.**
   - `SHA256SUMS`: sorted SHA-256 manifest of all emitted artifacts.
3. **Adversarial dual-path proof (`scripts/verify-reproducible-build.sh`):**
   - Exports tracked `HEAD` source into two paths of different lengths (`repro-src-a` vs `repro-longer-build-dir-b`), populates two separate `CARGO_HOME` and `CARGO_TARGET_DIR` paths, sets different `TZ` (`UTC` vs `Pacific/Auckland`) and `LC_ALL` (`C` vs `en_US.UTF-8`), runs `scripts/reproducible-build.sh` in both, asserts byte-for-byte identical SHA-256 on every artifact, validates canonical tar/gzip headers and member modes, and scans raw and unpacked artifacts for zero leaked host/build paths.
   - Full auditor mode (`--against <dir-or-SHA256SUMS>`) requires exact artifact-set equality (incomplete manifests missing `.rlib` entries fail closed unless `--crate-only` is explicitly passed).
4. **Keyless SLSA build provenance (`.github/workflows/release.yml`):**
   - Tagged releases (`v*`) verify tag/version parity, build and prove reproducibility **inside [`docker/reproducible.Dockerfile`](../docker/reproducible.Dockerfile)**, and attach Sigstore OIDC build provenance attestations via `actions/attest-build-provenance` (zero long-lived signing keys stored in CI secrets).

## 1. Verify Locally (Native Toolchain)

Requires `rustup` (automatically selects the pinned toolchain from `rust-toolchain.toml`), `git`, and `python3`:

```sh
# Prove bit-for-bit dual-path reproducibility and zero leaked paths on HEAD
./scripts/verify-reproducible-build.sh

# Build artifacts + SHA256SUMS into a chosen output directory
./scripts/reproducible-build.sh ./dist
```

### Audit a Downloaded Release Against a Fresh Local Rebuild

```sh
# Compare all artifacts (same target triple, e.g. x86_64-unknown-linux-gnu)
./scripts/verify-reproducible-build.sh --against /path/to/downloaded-release-dir

# Or compare directly against a downloaded SHA256SUMS file
./scripts/verify-reproducible-build.sh --against /path/to/SHA256SUMS

# On a different OS/architecture (e.g. macOS verifying a Linux release), verify the
# .crate archive directly (or use Docker below for full .rlib + .crate parity):
./scripts/verify-reproducible-build.sh --against /path/to/SHA256SUMS --crate-only
```

## 2. Verify Inside the Pinned OCI Container (Docker / Podman)

[`docker/reproducible.Dockerfile`](../docker/reproducible.Dockerfile) is the exact builder image used by [`.github/workflows/release.yml`](../.github/workflows/release.yml) and verified on every PR by [`.github/workflows/ci.yml`](../.github/workflows/ci.yml). It pins the multi-arch `debian:bookworm-slim` OCI index by SHA-256 digest and verifies the standalone official Rust `1.101.0` tarball against its exact SHA-256 checksum (Debian bookworm apt packages provide build/packaging tooling such as `git` and `python3`; `rmls` library targets compile pure Rust with zero C code).

```sh
# Build the builder image (replace docker with podman if preferred)
docker build -f docker/reproducible.Dockerfile -t rmls-repro docker/

# Run the adversarial dual-path proof inside the container
docker run --rm -v "$PWD:/workspace/rmls" rmls-repro

# Emit artifacts + SHA256SUMS into ./dist-linux
docker run --rm -v "$PWD:/workspace/rmls" rmls-repro ./scripts/verify-reproducible-build.sh --out /workspace/rmls/dist-linux

# Cross-verify an x86_64-unknown-linux-gnu GitHub release from any host (incl. Apple Silicon)
docker build --platform linux/amd64 -f docker/reproducible.Dockerfile -t rmls-repro-amd64 docker/
docker run --rm --platform linux/amd64 \
  -v "$PWD:/workspace/rmls" \
  -v "/path/to/downloaded-release:/audit:ro" \
  rmls-repro-amd64 \
  ./scripts/verify-reproducible-build.sh --against /audit/SHA256SUMS
```

## 3. Verify with Nix

[`flake.nix`](../flake.nix) and [`flake.lock`](../flake.lock) pin `nixpkgs` and `rust-overlay`, read [`rust-toolchain.toml`](../rust-toolchain.toml) directly, and vendor crates deterministically from [`Cargo.lock`](../Cargo.lock):

```sh
# Build reproducible artifacts in a pure Nix sandbox
nix build .#default
cat result/SHA256SUMS

# Or enter the pinned dev shell and run the dual-path verifier
nix develop --command ./scripts/verify-reproducible-build.sh
```

> **Note:** `nix build .#default` builds against a Nix-vendored dependency directory (remapped to `/cargo/<crate>` rather than `/cargo/registry/src/.../<crate>`), so `.rlib` hashes are reproducible across Nix hosts while `.crate` matches non-Nix builds for the same `SOURCE_DATE_EPOCH`.

## 4. Verify GitHub / SLSA Build Provenance Attestations

Every tagged release published by `.github/workflows/release.yml` carries Sigstore OIDC SLSA provenance attestations verifiable with the GitHub CLI (`gh`):

```sh
# Download release assets for a tag (e.g. v0.1.0)
gh release download v0.1.0 --repo marmot-protocol/rmls --dir ./release-v0.1.0

# Verify SHA256SUMS locally (Linux: sha256sum; macOS: shasum -a 256)
(cd ./release-v0.1.0 && (sha256sum -c SHA256SUMS 2>/dev/null || shasum -a 256 -c SHA256SUMS))

# Cryptographically verify SLSA provenance bound to marmot-protocol/rmls
gh attestation verify ./release-v0.1.0/rmls-0.1.0.crate --repo marmot-protocol/rmls
gh attestation verify ./release-v0.1.0/SHA256SUMS --repo marmot-protocol/rmls
gh attestation verify ./release-v0.1.0/librmls-0.1.0-x86_64-unknown-linux-gnu-default.rlib --repo marmot-protocol/rmls
gh attestation verify ./release-v0.1.0/librmls-0.1.0-x86_64-unknown-linux-gnu-libcrux-pq.rlib --repo marmot-protocol/rmls
```
