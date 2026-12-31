/-
  Formal verification of RFC 9420 Appendix C left-balanced binary tree math
  (including non-power-of-two right-child descent and `common_ancestor`)
  and §12.1.3 ghost-parent / right-half truncation invariants for `rmls`.
  Checked with Lean 4 (zero `sorry`, zero custom axioms).
-/

namespace RmlsTreeMath

/-- Number of nodes in a tree of `n` leaves (`0` if `n = 0`, else `2*n - 1`). -/
def nodeWidth (n : Nat) : Nat :=
  if n = 0 then 0 else 2 * n - 1

/-- Number of leaves in a tree of `w` nodes (`0` if `w = 0`, else `w / 2 + 1`). -/
def leafCount (w : Nat) : Nat :=
  if w = 0 then 0 else w / 2 + 1

/-- Whether node index `x` is a leaf (even). -/
def isLeaf (x : Nat) : Bool :=
  x % 2 == 0

/-- Leaf index to node index (`2 * l`). -/
def leafToNode (l : Nat) : Nat :=
  2 * l

/-- Node index to leaf index (`x / 2`). -/
def nodeToLeaf (x : Nat) : Nat :=
  x / 2

/-- Level of node `x` = number of trailing 1-bits in binary representation (exact for all `x`). -/
def level : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then 0
    else 1 + level ((n + 1) / 2)
termination_by n => n

/-- Structurally recursive level for kernel-checked `decide` (exact for `x < 2^32`). -/
def levelF : Nat → Nat → Nat
  | _, 0 => 0
  | x, fuel + 1 =>
    if x % 2 == 0 then 0
    else 1 + levelF (x / 2) fuel

/-- Structurally recursive floor log2 for kernel-checked `decide`. -/
def log2F : Nat → Nat → Nat
  | _, 0 => 0
  | x, fuel + 1 =>
    if x ≤ 1 then 0
    else 1 + log2F (x / 2) fuel

/-- Left child of interior node `x` (assumes `level x > 0`). -/
def left (x : Nat) : Nat :=
  let k := level x
  if k = 0 then x else x - 2 ^ (k - 1)

def leftF (x : Nat) : Nat :=
  let k := levelF x 32
  if k = 0 then x else x - 2 ^ (k - 1)

/-- RFC 9420 Appendix C right child with left-descent for non-power-of-two trees
    (matches `src/tree_math.rs::right`). -/
def rightDescend (r w : Nat) : Nat → Nat
  | 0 => r
  | fuel + 1 =>
    if r < w then r
    else rightDescend (leftF r) w fuel

def rightF (x n : Nat) : Nat :=
  let k := levelF x 32
  if k = 0 then x
  else
    let r := x + 2 ^ (k - 1)
    rightDescend r (nodeWidth n) 32

def parentStepF (x : Nat) : Nat :=
  let k := levelF x 32
  let b := (x / (2 ^ (k + 1))) % 2
  (x ||| (2 ^ k)) - b * (2 ^ (k + 1))

def rootF (n : Nat) : Nat :=
  let w := nodeWidth n
  if w = 0 then 0 else 2 ^ (log2F w 32) - 1

def parentAux (x w : Nat) : Nat → Nat
  | 0 => x
  | fuel + 1 =>
    let p := parentStepF x
    if p < w then p else parentAux p w fuel

def parentF (x n : Nat) : Nat :=
  parentAux x (nodeWidth n) 32

def siblingF (x n : Nat) : Nat :=
  let p := parentF x n
  if x < p then rightF p n else leftF p

def directPathAux (x r n : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if x = r then []
    else
      let p := parentF x n
      p :: directPathAux p r n fuel

def directPathF (x n : Nat) : List Nat :=
  directPathAux x (rootF n) n 32

def copathF (x n : Nat) : List Nat :=
  let dp := directPathF x n
  match dp with
  | [] => []
  | _ =>
    let nodes := (x :: dp).dropLast
    nodes.map (fun u => siblingF u n)

/-- Matches `src/tree_math.rs::common_ancestor`. -/
def commonAncestorF (x y : Nat) : Nat :=
  let lx := levelF x 32 + 1
  let ly := levelF y 32 + 1
  if lx ≤ ly && (x / (2 ^ ly)) == (y / (2 ^ ly)) then y
  else if ly ≤ lx && (x / (2 ^ lx)) == (y / (2 ^ lx)) then x
  else
    let diff := x ^^^ y
    let k := log2F diff 32
    let prefixVal := (x / (2 ^ (k + 1))) * (2 ^ (k + 1))
    prefixVal + (2 ^ k - 1)

def leafInSubtreeF (l node : Nat) : Bool :=
  let x := leafToNode l
  let k := levelF node 32
  if k = 0 then x == node
  else (x / (2 ^ (k + 1))) == (node / (2 ^ (k + 1)))

/-- Smallest power of 2 ≥ `n` (for `1 ≤ n ≤ 2^31`). -/
def nextPow2Aux (n acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel + 1 => if acc ≥ n then acc else nextPow2Aux n (2 * acc) fuel

def nextPow2 (n : Nat) : Nat :=
  if n = 0 then 0 else nextPow2Aux n 1 31

/-- §12.1.3 concrete wire-tree right-half non-emptiness check on `List Bool`
    (`true` = non-blank node, `false` = blank node).
    Models `RatchetTree::decode` padding wire nodes to `nextPow2(n_leaves)` and checking
    whether the right half of the full power-of-two tree contains at least one non-blank leaf. -/
def hasNonBlankLeafFrom (nodes : List Bool) (startNode : Nat) : Bool :=
  let rec go (xs : List Bool) (idx : Nat) : Bool :=
    match xs with
    | [] => false
    | b :: rest =>
      if idx ≥ startNode && idx % 2 == 0 && b then true
      else go rest (idx + 1)
  go nodes 0

def isValidWireTree (nodes : List Bool) : Bool :=
  let len := nodes.length
  if len == 0 then false
  else
    -- RFC 9420 §12.1.3: trailing node MUST be non-blank (matches `RatchetTree::decode`)
    match nodes.getLast? with
    | some true =>
      let fullLeaves := nextPow2 (len / 2 + 1)
      if fullLeaves ≤ 1 then true
      else
        -- Right half begins at leaf index `fullLeaves / 2`, i.e., node index `fullLeaves`
        hasNonBlankLeafFrom nodes fullLeaves
    | _ => false

-- ============================================================================
-- Universal Theorems (proved for ALL natural numbers, zero `sorry`)
-- ============================================================================

/-- Bijection (1): `leafCount (nodeWidth n) = n` for every `n ≥ 1`. -/
theorem nodeWidth_leafCount_inv (n : Nat) (hn : n ≥ 1) :
    leafCount (nodeWidth n) = n := by
  unfold nodeWidth leafCount
  have h1 : n ≠ 0 := by omega
  simp [h1]
  have h2 : 2 * n - 1 ≠ 0 := by omega
  simp [h2]
  omega

/-- Bijection (2): `nodeWidth (leafCount w) = w` for every odd `w`. -/
theorem leafCount_nodeWidth_inv (w : Nat) (hodd : w % 2 = 1) :
    nodeWidth (leafCount w) = w := by
  unfold leafCount nodeWidth
  have hw : w ≠ 0 := by omega
  simp [hw]
  omega

/-- Bijection (3): `leafToNode` and `nodeToLeaf` are inverses on all leaves. -/
theorem leaf_node_bijection (l : Nat) :
    isLeaf (leafToNode l) = true ∧ nodeToLeaf (leafToNode l) = l := by
  unfold isLeaf leafToNode nodeToLeaf
  constructor <;> simp <;> omega

theorem node_leaf_bijection (x : Nat) (hl : isLeaf x = true) :
    leafToNode (nodeToLeaf x) = x := by
  unfold isLeaf leafToNode nodeToLeaf at *
  simp at hl
  omega

/-- Even nodes have level 0. -/
theorem level_even_zero (x : Nat) (heven : x % 2 = 0) : level x = 0 := by
  cases x with
  | zero =>
    unfold level
    rfl
  | succ k =>
    unfold level
    simp [heven]

/-- Odd nodes have positive level. -/
theorem level_odd_pos (x : Nat) (hodd : x % 2 = 1) : level x ≥ 1 := by
  cases x with
  | zero => omega
  | succ k =>
    unfold level
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

/-- `isLeaf x = true ↔ level x = 0`. -/
theorem isLeaf_iff_level_zero (x : Nat) : isLeaf x = true ↔ level x = 0 := by
  constructor
  · intro h
    unfold isLeaf at h
    simp at h
    exact level_even_zero x h
  · intro h
    unfold isLeaf
    by_cases he : x % 2 = 0
    · simp [he]
    · have hodd : x % 2 = 1 := by omega
      have hpos := level_odd_pos x hodd
      omega

/-- Equivalence: fueled `levelF x fuel` equals exact `level x` whenever `x < 2 ^ fuel`. -/
theorem levelF_eq_level (fuel : Nat) : ∀ x, x < 2 ^ fuel → levelF x fuel = level x := by
  induction fuel with
  | zero =>
    intro x hx
    have h0 : x = 0 := by simp at hx; omega
    subst h0
    simp [levelF, level]
  | succ f ih =>
    intro x hx
    cases x with
    | zero =>
      simp [levelF, level]
    | succ k =>
      by_cases he : (k + 1) % 2 = 0
      · simp [levelF, level, he]
      · have hmod : ((k + 1) % 2 == 0) = false := by
          cases h : ((k + 1) % 2 == 0)
          · rfl
          · exfalso; simp at h; exact he h
        have hlt : (k + 1) / 2 < 2 ^ f := by
          rw [Nat.pow_succ] at hx
          omega
        unfold levelF level
        simp only [he, ↓reduceIte, hmod, Bool.false_eq_true]
        rw [ih ((k + 1) / 2) hlt]

theorem levelF32_eq_level (x : Nat) (hx : x < 2 ^ 32) : levelF x 32 = level x :=
  levelF_eq_level 32 x hx

/-- Every interior node's left child is strictly smaller than the node itself. -/
theorem left_lt_self (x : Nat) (hpos : level x ≥ 1) : left x < x := by
  unfold left
  have hne : level x ≠ 0 := by omega
  simp [hne]
  have h2 : 2 ^ (level x - 1) ≥ 1 := Nat.one_le_two_pow
  have hbound : ∀ n, n ≥ 2 ^ (level n) - 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind m ih =>
      cases m with
      | zero => simp [level]
      | succ k =>
        by_cases he : (k + 1) % 2 = 0
        · rw [level_even_zero (k + 1) he]; omega
        · unfold level
          simp [he]
          have hlt : (k + 1) / 2 < k + 1 := by omega
          have hsub := ih ((k + 1) / 2) hlt
          have hpow : 2 ^ (1 + level ((k + 1) / 2)) = 2 * 2 ^ (level ((k + 1) / 2)) := by
            rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm]
          rw [hpow]
          omega
  have hx := hbound x
  have hpow : 2 ^ (level x) = 2 * 2 ^ (level x - 1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hpos, Nat.pow_add, Nat.pow_one, Nat.mul_comm]
  omega

/-- §12.1.3 Truncation invariant: `nextPow2Aux` preserves power-of-two upper bound and
    guarantees `t > 1 → t / 2 < lastLeaf` (non-empty right half, zero ghost parents). -/
theorem truncation_sound_aux (n acc fuel : Nat)
    (_hn : n ≥ 1)
    (hacc_pow : ∃ k, acc = 2 ^ k)
    (hacc_lo : acc = 1 ∨ acc / 2 < n)
    (hfuel : acc * 2 ^ fuel ≥ n) :
    (∃ k, nextPow2Aux n acc fuel = 2 ^ k) ∧
    n ≤ nextPow2Aux n acc fuel ∧
    (nextPow2Aux n acc fuel > 1 → nextPow2Aux n acc fuel / 2 < n) := by
  induction fuel generalizing acc with
  | zero =>
    dsimp only [nextPow2Aux]
    have hge : acc ≥ n := by
      have : acc * 2 ^ 0 = acc := by simp
      omega
    refine ⟨hacc_pow, hge, ?_⟩
    intro hgt
    cases hacc_lo with
    | inl h1 => omega
    | inr hlt => exact hlt
  | succ f ih =>
    dsimp only [nextPow2Aux]
    by_cases hge : acc ≥ n
    · simp only [hge, ↓reduceIte]
      refine ⟨hacc_pow, trivial, ?_⟩
      intro hgt
      cases hacc_lo with
      | inl h1 => omega
      | inr hlt => exact hlt
    · simp only [hge, ↓reduceIte]
      rcases hacc_pow with ⟨k, rfl⟩
      have hpow' : ∃ k', 2 * 2 ^ k = 2 ^ k' := ⟨k + 1, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have hlo' : 2 * 2 ^ k = 1 ∨ (2 * 2 ^ k) / 2 < n := by
        right
        omega
      have hmul_eq : (2 * 2 ^ k) * 2 ^ f = 2 ^ k * 2 ^ (f + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ f) 2, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
      have hfuel' : (2 * 2 ^ k) * 2 ^ f ≥ n := by
        rw [hmul_eq]
        exact hfuel
      exact ih (2 * 2 ^ k) hpow' hlo' hfuel'

/-- Main §12.1.3 truncation theorem for all u32-bounded RFC 9420 trees (`1 ≤ lastLeaf ≤ 2^31`). -/
theorem truncation_eliminates_ghost_parents (lastLeaf : Nat)
    (hpos : lastLeaf ≥ 1) (hmax : lastLeaf ≤ 2 ^ 31) :
    (∃ k, nextPow2 lastLeaf = 2 ^ k) ∧
    lastLeaf ≤ nextPow2 lastLeaf ∧
    (nextPow2 lastLeaf > 1 → nextPow2 lastLeaf / 2 < lastLeaf) := by
  unfold nextPow2
  have hne : lastLeaf ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact truncation_sound_aux lastLeaf 1 31 hpos ⟨0, rfl⟩ (Or.inl rfl) (by omega)

/-- Universal §12.1.3 wire-tree theorem (1): for EVERY `prefix : List Bool`, ANY wire tree
    ending in a blank node (`false`) is rejected by `isValidWireTree` (F-22). -/
theorem isValidWireTree_rejects_trailing_blank (pfx : List Bool) :
    isValidWireTree (pfx ++ [false]) = false := by
  unfold isValidWireTree
  simp

/-- Universal §12.1.3 wire-tree theorem (2): for EVERY `nodes : List Bool`, if `isValidWireTree`
    accepts `nodes` and `nextPow2 (nodes.length / 2 + 1) > 1`, then the right half of the full
    power-of-two tree MUST contain at least one non-blank leaf (F-22). -/
theorem isValidWireTree_requires_nonempty_right_half (nodes : List Bool)
    (hvalid : isValidWireTree nodes = true)
    (hgt : nextPow2 (nodes.length / 2 + 1) > 1) :
    hasNonBlankLeafFrom nodes (nextPow2 (nodes.length / 2 + 1)) = true := by
  unfold isValidWireTree at hvalid
  by_cases hlen : nodes.length = 0
  · simp [hlen] at hvalid
  · simp only [beq_iff_eq, hlen, ↓reduceIte] at hvalid
    cases hlast : nodes.getLast? with
    | none => simp [hlast] at hvalid
    | some b =>
      cases b
      · simp [hlast] at hvalid
      · simp only [hlast] at hvalid
        have hnotle : ¬ (nextPow2 (nodes.length / 2 + 1) ≤ 1) := by omega
        simpa [hnotle] using hvalid

/-- Concrete §12.1.3 empty-right-half & trailing-blank rejections (including ghost-parent trees!). -/
theorem wire_tree_rejects_empty_right_half_len2 :
    isValidWireTree [true, false] = false := by decide
theorem wire_tree_rejects_empty_right_half_len2_nonblank :
    isValidWireTree [true, true] = false := by decide
theorem wire_tree_rejects_trailing_blank_len3 :
    isValidWireTree [true, true, false] = false := by decide
theorem wire_tree_rejects_empty_right_half_len4 :
    isValidWireTree [true, true, true, true] = false := by decide
theorem wire_tree_rejects_empty_right_half_len6_ghost :
    isValidWireTree [true, true, true, false, false, true] = false := by decide
theorem wire_tree_accepts_nonempty_right_half_len5 :
    isValidWireTree [true, true, true, true, true] = true := by decide

-- ============================================================================
-- Exhaustive Kernel-Checked Path, Copath, Right-Descent, CommonAncestor (with
-- Exact LCA Minimality & Child Separation) & Subtree Invariants for ALL n ∈ 1..=32
-- ============================================================================

def checkTreeInvariants (n : Nat) : Bool :=
  let w := nodeWidth n
  let r := rootF n
  let allNodes := List.range w
  let allLeaves := List.range n
  let nodeProps := allNodes.all fun x =>
    let dp := directPathF x n
    let cp := copathF x n
    let disjoint := dp.all (fun d => !cp.contains d)
    let sameLen := dp.length == cp.length
    let parentOk :=
      if x == r then dp.isEmpty
      else
        let p := parentF x n
        let s := siblingF x n
        p < w && s < w && s != x && parentF s n == p &&
        (if x < p then leftF p == x && rightF p n == s
         else rightF p n == x && leftF p == s)
    let subtreeOk :=
      if isLeaf x then
        let l := nodeToLeaf x
        dp.all (fun anc => leafInSubtreeF l anc) &&
        cp.all (fun sib => !leafInSubtreeF l sib)
      else true
    disjoint && sameLen && parentOk && subtreeOk
  let caProps := allLeaves.all fun l1 =>
    allLeaves.all fun l2 =>
      let n1 := leafToNode l1
      let n2 := leafToNode l2
      let ca := commonAncestorF n1 n2
      let symmetric := ca == commonAncestorF n2 n1
      let containsBoth := leafInSubtreeF l1 ca && leafInSubtreeF l2 ca
      let exactLca :=
        if l1 == l2 then ca == n1
        else
          -- Child separation (implies exact LCA minimality: no proper descendant contains both!)
          let lc := leftF ca
          let rc := rightF ca n
          !isLeaf ca &&
          ((leafInSubtreeF l1 lc && leafInSubtreeF l2 rc) ||
           (leafInSubtreeF l2 lc && leafInSubtreeF l1 rc))
      symmetric && containsBoth && exactLca
  nodeProps && caProps

theorem tree_invariants_all_1_to_32 :
    (List.range 32).all (fun i => checkTreeInvariants (i + 1)) = true := by decide

end RmlsTreeMath
