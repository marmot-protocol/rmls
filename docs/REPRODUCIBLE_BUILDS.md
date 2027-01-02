# Reproducible & Verifiable Builds

`rmls` supports bit-for-bit reproducible builds and keyless GitHub/SLSA build provenance attestations so independent auditors can verify that published `.crate` archives and release `.rlib` libraries correspond exactly to a signed source commit.

## What Is Guaranteed

1. **Pinned inputs:**
   - Rust toolchain is pinned in [`rust-toolchain.toml`](../rust-toolchain.toml) (`1.101.0`, with `rustfmt` and `clippy`) and enforced in sync across CI, release, audit, and Docker definitions.
   - All Rust dependencies are pinned in [`Cargo.lock`](../Cargo.lock) and built with `--locked`.
   - Every GitHub Action in `.github/workflows/` is pinned to a full 40-character commit SHA with least-privilege `permissions`.
2. **Deterministic outputs (`scripts/reproducible-build.sh`):**
   - `rmls-<version>.crate`: canonical tar entry ordering (UTF-8 byte sort), `uid=0`/`gid=0`, empty `uname`/`gname`, `mtime=$SOURCE_DATE_EPOCH`, normalized permissions, stripped `.cargo_vcs_info.json` (for VCS-independent bit identity across git checkouts, source tarballs, Docker, and Nix), and deterministic gzip header (`mtime=0`, no `FNAME`, OS byte `0x03`). **OS- and architecture-independent.**
   - `librmls-<version>-<target>-default.rlib` and `librmls-<version>-<target>-libcrux-pq.rlib`: compiled with `CARGO_INCREMENTAL=0`, `-C symbol-mangling-version=v0`, `-C codegen-units=1`, `-C debuginfo=0`, `TZ=UTC`, `LC_ALL=C`, and exhaustive `--remap-path-prefix` rules so zero checkout, `$HOME`, `CARGO_HOME`, `RUSTUP_HOME`, sysroot, or target paths leak into compiled artifacts. **Bit-for-bit reproducible for the same target triple and pinned Rust toolchain.**
   - `SHA256SUMS`: sorted SHA-256 manifest of all emitted artifacts.
3. **Adversarial dual-path proof (`scripts/verify-reproducible-build.sh`):**
   - Exports tracked `HEAD` source into two paths of different lengths (`repro-src-a` vs `repro-longer-build-dir-b`), populates two separate `CARGO_HOME` and `CARGO_TARGET_DIR` paths, sets different `TZ` (`UTC` vs `Pacific/Auckland`) and `LC_ALL` (`C` vs `en_US.UTF-8`), runs `scripts/reproducible-build.sh` in both, asserts byte-for-byte identical SHA-256 on every artifact, validates canonical tar/gzip headers, and scans raw and unpacked artifacts for zero leaked host/build paths.
4. **Keyless SLSA build provenance (`.github/workflows/release.yml`):**
   - Tagged releases (`v*`) verify tag/version parity, pass `scripts/verify-reproducible-build.sh`, and attach Sigstore OIDC build provenance attestations via `actions/attest-build-provenance` (zero long-lived signing keys stored in CI secrets).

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
# platform-independent .crate archive directly (or use Docker below for .rlib parity):
./scripts/verify-reproducible-build.sh --against /path/to/SHA256SUMS --crate-only
```

## 2. Verify Inside the Pinned OCI Container (Docker / Podman)

[`docker/reproducible.Dockerfile`](../docker/reproducible.Dockerfile) pins the multi-arch `debian:bookworm-slim` OCI index by SHA-256 digest and verifies the standalone official Rust `1.101.0` tarball against its exact SHA-256 checksum.

```sh
# Build the hermetic builder image (replace docker with podman if preferred)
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

[`flake.nix`](../flake.nix) reads [`rust-toolchain.toml`](../rust-toolchain.toml) directly via `rust-overlay` and vendors crates deterministically from [`Cargo.lock`](../Cargo.lock):

```sh
# Build reproducible artifacts in a pure Nix derivation
nix build .#default
cat result/SHA256SUMS

# Or enter the pinned dev shell and run the dual-path verifier
nix develop --command ./scripts/verify-reproducible-build.sh
```

> **Note:** `flake.lock` is intentionally generated on a Nix host (`nix flake lock`) rather than hand-written; pin it before distributing Nix-locked builds.

## 4. Verify GitHub / SLSA Build Provenance Attestations

Every tagged release published by `.github/workflows/release.yml` carries Sigstore OIDC SLSA provenance attestations verifiable with the GitHub CLI (`gh`):

```sh
# Download release assets for a tag (e.g. v0.1.0)
gh release download v0.1.0 --repo marmot-protocol/rmls --dir ./release-v0.1.0

# Verify SHA256SUMS locally
(cd ./release-v0.1.0 && sha256sum -c SHA256SUMS)

# Cryptographically verify SLSA provenance bound to marmot-protocol/rmls
gh attestation verify ./release-v0.1.0/rmls-0.1.0.crate --repo marmot-protocol/rmls
gh attestation verify ./release-v0.1.0/SHA256SUMS --repo marmot-protocol/rmls
gh attestation verify ./release-v0.1.0/librmls-0.1.0-x86_64-unknown-linux-gnu-default.rlib --repo marmot-protocol/rmls
gh attestation verify ./release-v0.1.0/librmls-0.1.0-x86_64-unknown-linux-gnu-libcrux-pq.rlib --repo marmot-protocol/rmls
```
