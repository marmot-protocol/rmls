#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rev=$(tr -d '[:space:]' < fixtures/ietf-revision.txt)
cache="${RMLS_CACHE:-${TMPDIR:-/tmp}/rmls}"
mkdir -p "$cache/refs" "$cache/ietf" fixtures
d="$cache/refs/mls-implementations"
if [[ ! -d "$d/.git" ]]; then git init -q "$d"; fi
git -C "$d" cat-file -e "$rev^{commit}" 2>/dev/null || git -C "$d" fetch --depth=1 https://github.com/mlswg/mls-implementations.git "$rev"
git -C "$d" archive "$rev" test-vectors | tar xf - --strip-components=1 -C "$cache/ietf"
if [[ ! -e fixtures/ietf ]]; then
    ln -s "$cache/ietf" fixtures/ietf
fi
shasum -a 256 -c fixtures/ietf-vectors.sha256
