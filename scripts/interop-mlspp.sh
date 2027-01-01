#!/usr/bin/env bash
set -euo pipefail

# Run the official IETF mlswg/mls-implementations interop test-runner against
# rmls (RustCrypto & LibcruxPq) <-> Cisco mlspp (C++ / OpenSSL) inside Docker.
# No host protoc, C++ compiler, or Go toolchain is required — only Docker.
#
# Usage:
#   ./scripts/interop-mlspp.sh                       # run full matrix (rustcrypto + libcrux)
#   RMLS_MLSPP_BACKENDS="rustcrypto" ./scripts/interop-mlspp.sh
#   RMLS_MLSPP_SUITES="1 3" ./scripts/interop-mlspp.sh
#   RMLS_MLSPP_DEEP_RANDOM=1 ./scripts/interop-mlspp.sh

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
GRPC_DIR="${ROOT_DIR}/interop/mlspp-grpc"

BACKENDS="${RMLS_MLSPP_BACKENDS:-rustcrypto libcrux}"
SUITES="${RMLS_MLSPP_SUITES:-1 3}"
# Six verbatim upstream IETF configs + reinit_fresh_gid.json (all 6 upstream ReInit
# scenarios with changeGroupID:true, matching rmls's F-02 fresh-group-id invariant).
CONFIGS="${RMLS_MLSPP_CONFIGS:-welcome_join.json commit.json application.json external_join.json external_proposals.json branch.json @reinit_fresh_gid.json}"
RUN_DEEP_RANDOM="${RMLS_MLSPP_DEEP_RANDOM:-1}"

NET_NAME="rmls-mlspp-net-$$"
RMLS_CTR="rmls-grpc-$$"
MLSPP_CTR="mlspp-grpc-$$"
STAGE_DIR=""

if ! command -v docker >/dev/null 2>&1; then
    echo "ERROR: docker CLI not found on PATH." >&2
    exit 1
fi
if ! docker info >/dev/null 2>&1; then
    echo "ERROR: Docker daemon is not running." >&2
    exit 1
fi

cleanup() {
    docker rm -f "${RMLS_CTR}" "${MLSPP_CTR}" >/dev/null 2>&1 || true
    docker network rm "${NET_NAME}" >/dev/null 2>&1 || true
    if [ -n "${STAGE_DIR}" ] && [ -d "${STAGE_DIR}" ]; then
        rm -rf "${STAGE_DIR}"
    fi
}
trap cleanup EXIT

if [ "${RMLS_MLSPP_SKIP_BUILD:-0}" != "1" ]; then
    echo "==> Building Docker images (rmls, Cisco mlspp, IETF test-runner)..."
    # Stage only required source files so Docker does not tar up local target/ artifacts
    STAGE_DIR="$(mktemp -d)"
    cp "${ROOT_DIR}/Cargo.toml" "${ROOT_DIR}/Cargo.lock" "${STAGE_DIR}/"
    cp -R "${ROOT_DIR}/src" "${ROOT_DIR}/benches" "${STAGE_DIR}/"
    mkdir -p "${STAGE_DIR}/interop"
    cp -R "${GRPC_DIR}" "${STAGE_DIR}/interop/mlspp-grpc"
    rm -rf "${STAGE_DIR}/interop/mlspp-grpc/target"

    docker build -t rmls-interop-rmls -f "${GRPC_DIR}/Dockerfile.rmls" "${STAGE_DIR}"
    docker build -t rmls-interop-mlspp -f "${GRPC_DIR}/Dockerfile.mlspp" "${GRPC_DIR}"
    docker build -t rmls-interop-test-runner -f "${GRPC_DIR}/Dockerfile.test-runner" "${GRPC_DIR}"
fi

PASS_COUNT=0
FAIL_COUNT=0

for backend in ${BACKENDS}; do
    echo ""
    echo "==> Starting rmls (${backend}) and Cisco mlspp gRPC servers on network ${NET_NAME}..."
    docker rm -f "${RMLS_CTR}" "${MLSPP_CTR}" >/dev/null 2>&1 || true
    docker network rm "${NET_NAME}" >/dev/null 2>&1 || true
    docker network create "${NET_NAME}" >/dev/null

    docker run -d --name "${RMLS_CTR}" --network "${NET_NAME}" \
        rmls-interop-rmls --port 50051 --backend "${backend}" >/dev/null
    docker run -d --name "${MLSPP_CTR}" --network "${NET_NAME}" \
        rmls-interop-mlspp -live 50052 >/dev/null
    sleep 2

    for suite in ${SUITES}; do
        suite_hex="0x$(printf '%04x' "${suite}")"
        for cfg in ${CONFIGS}; do
            if [[ "${cfg}" == @* ]]; then
                local_name="${cfg#@}"
                cfg_path="/extra-configs/${local_name}"
                label="${local_name}"
            else
                cfg_path="/src/mls-implementations/interop/configs/${cfg}"
                label="${cfg}"
            fi

            OUT="$(docker run --rm --network "${NET_NAME}" \
                rmls-interop-test-runner \
                -fail-fast \
                -client "${RMLS_CTR}:50051" \
                -client "${MLSPP_CTR}:50052" \
                -suite "${suite}" \
                -config "${cfg_path}" 2>&1)" || {
                echo "FAIL backend=${backend} suite=${suite_hex} config=${label}"
                if grep -q '"error":' <<<"${OUT}"; then
                    grep -B 2 -A 8 '"error":' <<<"${OUT}" | head -n 40 || true
                else
                    echo "${OUT}" | tail -n 60
                fi
                FAIL_COUNT=$((FAIL_COUNT + 1))
                continue
            }
            if grep -q '"error":' <<<"${OUT}"; then
                echo "FAIL backend=${backend} suite=${suite_hex} config=${label}"
                grep -B 2 -A 8 '"error":' <<<"${OUT}" | head -n 40 || true
                FAIL_COUNT=$((FAIL_COUNT + 1))
            else
                echo "PASS backend=${backend} suite=${suite_hex} config=${label} (public + private, all actor combinations)"
                PASS_COUNT=$((PASS_COUNT + 1))
            fi
        done

        if [ "${RUN_DEEP_RANDOM}" = "1" ]; then
            OUT="$(docker run --rm --network "${NET_NAME}" \
                rmls-interop-test-runner \
                -fail-fast \
                -random \
                -client "${RMLS_CTR}:50051" \
                -client "${MLSPP_CTR}:50052" \
                -suite "${suite}" \
                -config "/src/mls-implementations/interop/configs/deep_random.json" 2>&1)" || {
                echo "FAIL backend=${backend} suite=${suite_hex} config=deep_random.json"
                echo "${OUT}" | tail -n 60
                FAIL_COUNT=$((FAIL_COUNT + 1))
                continue
            }
            if grep -q '"error":' <<<"${OUT}"; then
                echo "FAIL backend=${backend} suite=${suite_hex} config=deep_random.json"
                grep -B 2 -A 8 '"error":' <<<"${OUT}" | head -n 40 || true
                FAIL_COUNT=$((FAIL_COUNT + 1))
            else
                echo "PASS backend=${backend} suite=${suite_hex} config=deep_random.json (random client assignment)"
                PASS_COUNT=$((PASS_COUNT + 1))
            fi
        fi
    done
done

echo ""
echo "==> Cisco mlspp interop summary: ${PASS_COUNT} passed, ${FAIL_COUNT} failed"
if [ "${FAIL_COUNT}" -ne 0 ]; then
    exit 1
fi
