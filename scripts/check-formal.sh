#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

export PATH="$HOME/.elan/bin:$HOME/.local/share/rmls-tools/jre/Contents/Home/bin:$HOME/.cargo/bin:$PATH"
TLA_JAR="${TLA2TOOLS_JAR:-$HOME/.local/share/rmls-tools/tla2tools.jar}"

WORK_DIR="$(mktemp -d /tmp/rmls-formal.XXXXXX)"
trap 'rm -rf "$WORK_DIR"; rm -f formal/tla/*_TTrace_*' EXIT

echo "=== 1. Lean 4 Formal Proofs & Zero-Custom-Axiom Check ==="
lean -DwarningAsError=true formal/lean/TreeMath.lean
lean -DwarningAsError=true formal/lean/Codec.lean
lean -DwarningAsError=true formal/lean/Protocol.lean
{
    cat formal/lean/TreeMath.lean
    printf '\n#print axioms RmlsTreeMath.truncation_eliminates_ghost_parents\n#print axioms RmlsTreeMath.isValidWireTree_rejects_trailing_blank\n#print axioms RmlsTreeMath.isValidWireTree_requires_nonempty_right_half\n#print axioms RmlsTreeMath.tree_invariants_all_1_to_32\n'
} > "$WORK_DIR/check_ax_tree.lean"
{
    cat formal/lean/Codec.lean
    printf '\n#print axioms RmlsCodec.decode_encode_roundtrip\n#print axioms RmlsCodec.decode_canonical_unique\n#print axioms RmlsCodec.decode_rejects_nonminimal_2byte\n'
} > "$WORK_DIR/check_ax_codec.lean"
{
    cat formal/lean/Protocol.lean
    printf '\n#print axioms RmlsProtocol.deriveLeaf_preserves_invariant\n#print axioms RmlsProtocol.resolution_delivers_to_owned_key\n#print axioms RmlsProtocol.filtered_copath_covers_every_present_peer\n#print axioms RmlsProtocol.resolution_excludes_blank_leaves\n'
} > "$WORK_DIR/check_ax_proto.lean"
for f in check_ax_tree.lean check_ax_codec.lean check_ax_proto.lean; do
    ax_out="$(lean "$WORK_DIR/$f" 2>&1)"
    if echo "$ax_out" | grep -q "sorryAx"; then
        echo "FAIL: sorryAx detected in $f!"
        echo "$ax_out"
        exit 1
    fi
    # Reject any non-standard axiom outside Lean kernel's {propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.trustCompiler}
    bad_ax="$(echo "$ax_out" | { grep "depends on axioms:" || true; } | { grep -Ev '\[(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool|Lean\.trustCompiler)(, (propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool|Lean\.trustCompiler))*\]' || true; })"
    if [ -n "$bad_ax" ]; then
        echo "FAIL: unexpected custom axiom detected in $f!"
        echo "$bad_ax"
        exit 1
    fi
done
echo "PASS: Lean 4 verified TreeMath (LCA minimality + §12.1.3), Codec (∀v < 2^30), and Protocol (∀d SecretTree + TreeKEM key-ownership/filtered-copath/blank-exclusion) with -DwarningAsError=true and verified ZERO sorryAx / custom axioms."

echo "=== 2. Lean 4 Negative Mutation Checks (6 mutations) ==="
sed 's/hasNonBlankLeafFrom nodes fullLeaves/true/' formal/lean/TreeMath.lean > "$WORK_DIR/mut_right_half.lean"
if lean "$WORK_DIR/mut_right_half.lean" >/dev/null 2>&1; then
    echo "FAIL: Lean 4 failed to reject mutated empty-right-half check!"
    exit 1
fi
sed 's/rightDescend r (nodeWidth n) 32/r/' formal/lean/TreeMath.lean > "$WORK_DIR/mut_right_descent.lean"
if lean "$WORK_DIR/mut_right_descent.lean" >/dev/null 2>&1; then
    echo "FAIL: Lean 4 failed to reject broken non-power-of-two right child descent!"
    exit 1
fi
sed 's/nextPow2Aux n 1 31/n/' formal/lean/TreeMath.lean > "$WORK_DIR/mut_pow2.lean"
if lean "$WORK_DIR/mut_pow2.lean" >/dev/null 2>&1; then
    echo "FAIL: Lean 4 failed to reject broken nextPow2 truncation!"
    exit 1
fi
sed 's/if v < 64 then none else some (v, tail)/some (v, tail)/' formal/lean/Codec.lean > "$WORK_DIR/mut_varint.lean"
if lean "$WORK_DIR/mut_varint.lean" >/dev/null 2>&1; then
    echo "FAIL: Lean 4 failed to reject non-minimal 2-byte varint mutation!"
    exit 1
fi
sed 's/| .sleaf _ _, \[\] => .sleaf none true/| .sleaf s _, [] => .sleaf s true/' formal/lean/Protocol.lean > "$WORK_DIR/mut_erasure.lean"
if lean "$WORK_DIR/mut_erasure.lean" >/dev/null 2>&1; then
    echo "FAIL: Lean 4 failed to reject SecretTree leaf-erasure omission!"
    exit 1
fi
sed 's/| .rnode true unmerged _ _ => \[\] :: unmerged/| .rnode true _ _ _ => [[]]/' formal/lean/Protocol.lean > "$WORK_DIR/mut_unmerged.lean"
if lean "$WORK_DIR/mut_unmerged.lean" >/dev/null 2>&1; then
    echo "FAIL: Lean 4 failed to reject unmerged-leaf omission from TreeKEM resolution!"
    exit 1
fi
echo "PASS: Lean 4 caught all 6 injected mutations (empty-right-half, non-pow2 right descent, nextPow2, non-minimal varint, SecretTree erasure, TreeKEM unmerged-leaf omission)."

echo "=== 3. TLA+ / TLC Generic MLS Models (3 models) ==="
java -XX:+UseParallelGC -cp "$TLA_JAR" tlc2.TLC \
    -workers auto -cleanup -metadir "$WORK_DIR/tlc-group" \
    -config formal/tla/RmlsGroup.cfg formal/tla/RmlsGroup.tla
java -XX:+UseParallelGC -cp "$TLA_JAR" tlc2.TLC \
    -workers auto -cleanup -metadir "$WORK_DIR/tlc-ds" \
    -config formal/tla/RmlsMultiMemberDS.cfg formal/tla/RmlsMultiMemberDS.tla
java -XX:+UseParallelGC -cp "$TLA_JAR" tlc2.TLC \
    -workers auto -cleanup -metadir "$WORK_DIR/tlc-snap" \
    -config formal/tla/RmlsMultiGroupSnapshot.cfg formal/tla/RmlsMultiGroupSnapshot.tla
echo "PASS: TLC verified RmlsGroup, RmlsMultiMemberDS (3-member async DS + ExternalCommit + competing commits), and RmlsMultiGroupSnapshot (crash-recovery CAS + ReInit/Branch + single-use vs LastResort KP)."

echo "=== 4. TLA+ / TLC Negative Mutation Checks (4 invariant-specific mutants) ==="
check_tlc_mutant() {
    local name="$1" cfg="$2" tla="$3" expected="$4"
    set +e
    local out
    out="$(java -XX:+UseParallelGC -cp "$TLA_JAR" tlc2.TLC \
        -workers auto -cleanup -metadir "$WORK_DIR/tlc-mut-$name" \
        -config "$cfg" "$tla" 2>&1)"
    local rc=$?
    set -e
    rm -f formal/tla/*_TTrace_*
    if [ "$rc" -eq 0 ] || ! echo "$out" | grep -q "$expected"; then
        echo "FAIL: TLC did not report '$expected' on mutant $name!"
        echo "$out"
        exit 1
    fi
}
check_tlc_mutant "padding" formal/tla/RmlsGroupMutant.cfg formal/tla/RmlsGroupMutant.tla "Invariant ConsumedEqualsDelivered is violated"
check_tlc_mutant "selfremove" formal/tla/RmlsGroupMutantSelfRemove.cfg formal/tla/RmlsGroupMutantSelfRemove.tla "Invariant SelfRemoveAtMostOncePerEpoch is violated"
check_tlc_mutant "stalemerge" formal/tla/RmlsMultiMemberDSMutant.cfg formal/tla/RmlsMultiMemberDSMutant.tla "Invariant SingleWinningTreePerEpoch is violated"
check_tlc_mutant "cas" formal/tla/RmlsMultiGroupSnapshotMutant.cfg formal/tla/RmlsMultiGroupSnapshotMutant.tla "Invariant NoNonceReuseAcrossCrash is violated"
echo "PASS: TLC specifically caught all 4 injected mutations (NonzeroPadding burn, SelfRemove clear, stale merge fork, missing CAS nonce reuse)."

echo "=== 5. Live Rust -> TLA+ Refinement Trace Validation ==="
cp formal/tla/RmlsGroup.tla "$WORK_DIR/RmlsGroup.tla"
RMLS_WRITE_TLA_TRACE="$WORK_DIR/RmlsLiveTrace.tla" cargo test --locked --test audit_regressions export_and_validate_live_tla_trace --quiet
cat > "$WORK_DIR/RmlsLiveTrace.cfg" <<'EOF'
SPECIFICATION Spec
INVARIANT TraceInvariants
PROPERTY RefinementStep
EOF
java -XX:+UseParallelGC -cp "$TLA_JAR" tlc2.TLC \
    -workers 1 -deadlock -cleanup -metadir "$WORK_DIR/tlc-trace" \
    -config "$WORK_DIR/RmlsLiveTrace.cfg" "$WORK_DIR/RmlsLiveTrace.tla"
echo "PASS: TLC verified live Rust rmls trace refines RmlsGroup!Init / RmlsGroup!Next and satisfies all invariants."

echo "=== 6. Kani Rust MIR Bounded Model Checking ==="
if command -v cargo-kani >/dev/null 2>&1; then
    cargo kani --lib
    echo "PASS: Kani verified all Rust MIR panic-freedom and invariant harnesses."
elif [ "${ALLOW_SKIP_KANI:-0}" = "1" ]; then
    echo "SKIP: cargo-kani not installed (ALLOW_SKIP_KANI=1)."
else
    echo "FAIL: cargo-kani not installed in PATH (set ALLOW_SKIP_KANI=1 to skip)."
    exit 1
fi

echo "ALL FORMAL CHECKS PASSED."
