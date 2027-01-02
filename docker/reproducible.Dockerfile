# Hermetic, digest-pinned OCI build environment for bit-for-bit reproducible rmls builds.
#
# Base image: multi-arch debian:bookworm-slim OCI index pinned by SHA-256 digest.
# Toolchain: official standalone Rust 1.101.0 tarball verified by exact SHA-256 checksum
# (must stay in sync with rust-toolchain.toml).
FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c

ARG RUST_VERSION=1.101.0

ENV DEBIAN_FRONTEND=noninteractive \
    TZ=UTC \
    LC_ALL=C \
    LANG=C \
    CARGO_INCREMENTAL=0 \
    CARGO_HOME=/cargo-home

RUN set -eux; \
    apt-get update; \
    apt-get install -y --no-install-recommends \
        ca-certificates \
        curl \
        gcc \
        git \
        libc6-dev \
        python3 \
        xz-utils; \
    rm -rf /var/lib/apt/lists/*; \
    dpkgArch="$(dpkg --print-architecture)"; \
    case "${dpkgArch}" in \
        amd64) \
            rustArch="x86_64-unknown-linux-gnu"; \
            rustSha256="1ca5a637c974ee38f38baf6d2bc697d87dc9c221579982d00b44a179f67a8858"; \
            ;; \
        arm64) \
            rustArch="aarch64-unknown-linux-gnu"; \
            rustSha256="e220bb96590b2916669dc431dda267366907fdedfc5a9e6877cf47cb70e93d17"; \
            ;; \
        *) \
            echo "Unsupported architecture: ${dpkgArch}" >&2; \
            exit 1; \
            ;; \
    esac; \
    url="https://static.rust-lang.org/dist/rust-${RUST_VERSION}-${rustArch}.tar.xz"; \
    curl -sSfL -o /tmp/rust.tar.xz "${url}"; \
    echo "${rustSha256}  /tmp/rust.tar.xz" | sha256sum -c -; \
    mkdir -p /tmp/rust-install; \
    tar -xJf /tmp/rust.tar.xz -C /tmp/rust-install --strip-components=1; \
    /tmp/rust-install/install.sh \
        --prefix=/usr/local \
        --components="rustc,cargo,rust-std-${rustArch},clippy-preview,rustfmt-preview"; \
    rm -rf /tmp/rust.tar.xz /tmp/rust-install; \
    rustc --version | grep -q "^rustc ${RUST_VERSION} "; \
    cargo --version; \
    git config --system --add safe.directory '*'

WORKDIR /workspace/rmls

CMD ["./scripts/verify-reproducible-build.sh"]
