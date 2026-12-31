/-
  Universal Lean 4 formal verification of RFC 9420 core tree-cryptographic invariants:
    1. RFC 9420 §9 SecretTree Forward-Secrecy Erasure & Derivation Preservation
       (proved universally for ALL tree depths `d : Nat`).
    2. RFC 9420 §7.4–7.5 TreeKEM Copath Partition & Resolution Delivery
       (proved universally for ALL tree depths `d : Nat`).
  Zero `sorry`, zero custom axioms.
-/

namespace RmlsProtocol

/-- Path from root down a binary tree (`false` = left, `true` = right). -/
abbrev Path := List Bool

-- ============================================================================
-- Part 1: RFC 9420 §9 SecretTree Forward-Secrecy Erasure (Universal ∀ d : Nat)
-- ============================================================================

/-- Binary SecretTree mirroring `src/secret_tree.rs`:
    - `sleaf sec derived`: leaf node secret (optional) + whether `(handshake, application)` ratchets
      have been derived & leaf secret erased.
    - `snode sec left right`: interior node secret (optional) + children. -/
inductive STree where
  | sleaf (sec : Option Nat) (derived : Bool)
  | snode (sec : Option Nat) (left right : STree)
  deriving DecidableEq

/-- Depth predicate: `isFullDepth d t` asserts `t` is a full binary tree of depth `d` (`2^d` leaves). -/
def isFullDepth : Nat → STree → Prop
  | 0, .sleaf _ _ => True
  | d + 1, .snode _ l r => isFullDepth d l ∧ isFullDepth d r
  | _, _ => False

/-- Count of remaining `some` secrets along the path from root to leaf `p`. -/
def ancestorSecretCount : STree → Path → Nat
  | .sleaf s _, [] => if s.isSome then 1 else 0
  | .snode s l r, dir :: rest =>
    (if s.isSome then 1 else 0) + ancestorSecretCount (if dir then r else l) rest
  | _, _ => 0

/-- Whether leaf `p` has already derived its `(handshake, application)` ratchets. -/
def isLeafDerived : STree → Path → Bool
  | .sleaf _ d, [] => d
  | .snode _ l r, dir :: rest => isLeafDerived (if dir then r else l) rest
  | _, _ => false

/-- Core RFC 9420 §9 SecretTree forward-secrecy & liveness invariant:
    For EVERY leaf path `p` of length `d`:
    - If leaf `p` has been derived, ZERO secrets remain anywhere on its ancestor path (`= 0`).
    - If leaf `p` has NOT been derived, EXACTLY ONE ancestor secret remains (`= 1`). -/
def SecretTreeInvariant (d : Nat) (t : STree) : Prop :=
  isFullDepth d t ∧
  ∀ p : Path, p.length = d →
    if isLeafDerived t p then ancestorSecretCount t p = 0
    else ancestorSecretCount t p = 1

/-- Construct an empty (all-`none`, `derived = false`) full binary tree of depth `d`. -/
def emptySubtree : Nat → STree
  | 0 => .sleaf none false
  | d + 1 => .snode none (emptySubtree d) (emptySubtree d)

/-- Fresh RFC 9420 §9 `SecretTree::new`: root holds `some rootSecret`, all descendants empty. -/
def initSecretTree (rootSecret : Nat) : Nat → STree
  | 0 => .sleaf (some rootSecret) false
  | d + 1 => .snode (some rootSecret) (emptySubtree d) (emptySubtree d)

/-- Place a derived child secret at the root of an empty subtree (modeling `expand_with_label`). -/
def setRootSecret (s : Nat) : STree → STree
  | .sleaf _ d => .sleaf (some s) d
  | .snode _ l r => .snode (some s) l r

/-- Exact model of `SecretTree::ensure_leaf_ratchets` (`src/secret_tree.rs`):
    descends along `p`, splitting any `some` parent into both children while erasing the parent
    to `none`, and at the target leaf erases the leaf secret to `none` and marks `derived = true`. -/
def deriveLeaf : STree → Path → STree
  | .sleaf _ _, [] => .sleaf none true
  | .snode s l r, dir :: rest =>
    match s with
    | some k =>
      let l' := setRootSecret (2 * k + 1) l
      let r' := setRootSecret (2 * k + 2) r
      if dir then .snode none l' (deriveLeaf r' rest)
      else .snode none (deriveLeaf l' rest) r'
    | none =>
      if dir then .snode none l (deriveLeaf r rest)
      else .snode none (deriveLeaf l rest) r
  | t, _ => t

/-- Helper: in `emptySubtree d`, every leaf has `derived = false` and `0` secrets on its path. -/
theorem emptySubtree_props (d : Nat) :
    isFullDepth d (emptySubtree d) ∧
    ∀ p : Path, p.length = d →
      isLeafDerived (emptySubtree d) p = false ∧ ancestorSecretCount (emptySubtree d) p = 0 := by
  induction d with
  | zero =>
    refine ⟨trivial, ?_⟩
    intro p hp
    cases p with
    | nil => simp [emptySubtree, isLeafDerived, ancestorSecretCount]
    | cons _ _ => simp at hp
  | succ k ih =>
    rcases ih with ⟨hfull, hleaf⟩
    refine ⟨⟨hfull, hfull⟩, ?_⟩
    intro p hp
    cases p with
    | nil => simp at hp
    | cons dir rest =>
      have hr : rest.length = k := by simp at hp; exact hp
      cases dir <;> simp [emptySubtree, isLeafDerived, ancestorSecretCount, hleaf rest hr]

/-- Universal Theorem 1: `initSecretTree` satisfies `SecretTreeInvariant` for ALL depths `d : Nat`. -/
theorem initSecretTree_invariant (s d : Nat) :
    SecretTreeInvariant d (initSecretTree s d) := by
  cases d with
  | zero =>
    refine ⟨trivial, ?_⟩
    intro p hp
    cases p with
    | nil => simp [initSecretTree, isLeafDerived, ancestorSecretCount]
    | cons _ _ => simp at hp
  | succ k =>
    have he := emptySubtree_props k
    refine ⟨⟨he.1, he.1⟩, ?_⟩
    intro p hp
    cases p with
    | nil => simp at hp
    | cons dir rest =>
      have hr : rest.length = k := by simp at hp; exact hp
      have hrl := he.2 rest hr
      cases dir <;> simp [initSecretTree, isLeafDerived, ancestorSecretCount, hrl.1, hrl.2]

/-- Helper: setting the root secret of a tree that currently has `0` ancestor secrets and
    `derived = false` everywhere yields a `SecretTreeInvariant` tree! -/
theorem setRootSecret_invariant (d s : Nat) (t : STree)
    (hfull : isFullDepth d t)
    (hzero : ∀ p, p.length = d → isLeafDerived t p = false ∧ ancestorSecretCount t p = 0) :
    SecretTreeInvariant d (setRootSecret s t) := by
  cases d with
  | zero =>
    cases t with
    | sleaf _ _ =>
      have h0 := hzero [] rfl
      simp [isLeafDerived] at h0
      refine ⟨trivial, ?_⟩
      intro p hp
      cases p with
      | nil => simp [setRootSecret, isLeafDerived, ancestorSecretCount, h0.1]
      | cons _ _ => simp at hp
    | snode _ _ _ => cases hfull
  | succ k =>
    cases t with
    | sleaf _ _ => cases hfull
    | snode sec l r =>
      rcases hfull with ⟨hl, hr⟩
      refine ⟨⟨hl, hr⟩, ?_⟩
      intro p hp
      cases p with
      | nil => simp at hp
      | cons dir rest =>
        have hlen : rest.length = k := by simp at hp; exact hp
        have h1 := hzero (dir :: rest) hp
        cases dir
        · simp [isLeafDerived, ancestorSecretCount] at h1
          simp [setRootSecret, isLeafDerived, ancestorSecretCount, h1.1, h1.2.2]
        · simp [isLeafDerived, ancestorSecretCount] at h1
          simp [setRootSecret, isLeafDerived, ancestorSecretCount, h1.1, h1.2.2]

/-- Universal Theorem 2 (`deriveLeaf_preserves_invariant`):
    For EVERY depth `d`, EVERY invariant-satisfying `SecretTree`, and EVERY leaf `p`:
    1. `deriveLeaf t p` preserves `SecretTreeInvariant d`.
    2. Leaf `p` is marked derived AND has `ancestorSecretCount = 0` (forward-secrecy erasure!).
    3. Every OTHER leaf `q ≠ p` keeps its exact derived/uninitialized status! -/
theorem deriveLeaf_preserves_invariant (d : Nat) :
    ∀ (t : STree) (p : Path),
      p.length = d →
      SecretTreeInvariant d t →
      SecretTreeInvariant d (deriveLeaf t p) ∧
      isLeafDerived (deriveLeaf t p) p = true ∧
      (∀ q : Path, q.length = d → q ≠ p → isLeafDerived (deriveLeaf t p) q = isLeafDerived t q) := by
  induction d with
  | zero =>
    intro t p hp hinv
    cases p with
    | cons _ _ => simp at hp
    | nil =>
      cases t with
      | snode _ _ _ => exact False.elim hinv.1
      | sleaf s drv =>
        refine ⟨⟨trivial, ?_⟩, ?_, ?_⟩
        · intro q hq
          cases q with
          | nil => simp [deriveLeaf, isLeafDerived, ancestorSecretCount]
          | cons _ _ => simp at hq
        · simp [deriveLeaf, isLeafDerived]
        · intro q hq hne
          cases q with
          | nil => exact False.elim (hne rfl)
          | cons _ _ => simp at hq
  | succ k ih =>
    intro t p hp hinv
    cases p with
    | nil => simp at hp
    | cons dir rest =>
      have hrest : rest.length = k := by simp at hp; exact hp
      cases t with
      | sleaf _ _ => exact False.elim hinv.1
      | snode sec l r =>
        rcases hinv with ⟨⟨hl, hr⟩, hpaths⟩
        cases sec with
        | none =>
          have hinv_l : SecretTreeInvariant k l := by
            refine ⟨hl, ?_⟩
            intro q hq
            have h := hpaths (false :: q) (by simp [hq])
            simpa [isLeafDerived, ancestorSecretCount] using h
          have hinv_r : SecretTreeInvariant k r := by
            refine ⟨hr, ?_⟩
            intro q hq
            have h := hpaths (true :: q) (by simp [hq])
            simpa [isLeafDerived, ancestorSecretCount] using h
          cases dir
          · rcases ih l rest hrest hinv_l with ⟨hl_inv, hl_drv, hl_other⟩
            refine ⟨⟨⟨hl_inv.1, hr⟩, ?_⟩, ?_, ?_⟩
            · intro q hq
              cases q with
              | nil => simp at hq
              | cons dq qr =>
                have hqr : qr.length = k := by simp at hq; exact hq
                cases dq
                · simpa [deriveLeaf, isLeafDerived, ancestorSecretCount] using hl_inv.2 qr hqr
                · simpa [deriveLeaf, isLeafDerived, ancestorSecretCount] using hinv_r.2 qr hqr
            · simpa [deriveLeaf, isLeafDerived] using hl_drv
            · intro q hq hne
              cases q with
              | nil => simp at hq
              | cons dq qr =>
                have hqr : qr.length = k := by simp at hq; exact hq
                cases dq
                · have hne' : qr ≠ rest := fun heq => hne (by subst heq; rfl)
                  simpa [deriveLeaf, isLeafDerived] using hl_other qr hqr hne'
                · simp [deriveLeaf, isLeafDerived]
          · rcases ih r rest hrest hinv_r with ⟨hr_inv, hr_drv, hr_other⟩
            refine ⟨⟨⟨hl, hr_inv.1⟩, ?_⟩, ?_, ?_⟩
            · intro q hq
              cases q with
              | nil => simp at hq
              | cons dq qr =>
                have hqr : qr.length = k := by simp at hq; exact hq
                cases dq
                · simpa [deriveLeaf, isLeafDerived, ancestorSecretCount] using hinv_l.2 qr hqr
                · simpa [deriveLeaf, isLeafDerived, ancestorSecretCount] using hr_inv.2 qr hqr
            · simpa [deriveLeaf, isLeafDerived] using hr_drv
            · intro q hq hne
              cases q with
              | nil => simp at hq
              | cons dq qr =>
                have hqr : qr.length = k := by simp at hq; exact hq
                cases dq
                · simp [deriveLeaf, isLeafDerived]
                · have hne' : qr ≠ rest := fun heq => hne (by subst heq; rfl)
                  simpa [deriveLeaf, isLeafDerived] using hr_other qr hqr hne'
        | some sVal =>
          -- Root holds `some sVal`, so BOTH `l` and `r` MUST have derived=false and 0 secrets!
          have hl_zero : ∀ q, q.length = k → isLeafDerived l q = false ∧ ancestorSecretCount l q = 0 := by
            intro q hq
            have h := hpaths (false :: q) (by simp [hq])
            simp [isLeafDerived, ancestorSecretCount] at h
            by_cases hd : isLeafDerived l q = true
            · simp [hd] at h
            · have hfd : isLeafDerived l q = false := by cases h1 : isLeafDerived l q <;> simp_all
              simp [hfd] at h
              exact ⟨hfd, h⟩
          have hr_zero : ∀ q, q.length = k → isLeafDerived r q = false ∧ ancestorSecretCount r q = 0 := by
            intro q hq
            have h := hpaths (true :: q) (by simp [hq])
            simp [isLeafDerived, ancestorSecretCount] at h
            by_cases hd : isLeafDerived r q = true
            · simp [hd] at h
            · have hfd : isLeafDerived r q = false := by cases h1 : isLeafDerived r q <;> simp_all
              simp [hfd] at h
              exact ⟨hfd, h⟩
          have hl'_inv := setRootSecret_invariant k (2 * sVal + 1) l hl hl_zero
          have hr'_inv := setRootSecret_invariant k (2 * sVal + 2) r hr hr_zero
          have hdrv_setRoot : ∀ (v : Nat) (sub : STree) (q : Path),
              q.length = k → (∀ x, x.length = k → isLeafDerived sub x = false ∧ ancestorSecretCount sub x = 0) →
              isLeafDerived (setRootSecret v sub) q = false := by
            intro v sub q hq hz
            cases k with
            | zero =>
              cases q with
              | cons _ _ => simp at hq
              | nil =>
                cases sub with
                | sleaf _ d => have := (hz [] rfl).1; simp [setRootSecret, isLeafDerived] at this ⊢; exact this
                | snode _ _ _ => simp [setRootSecret, isLeafDerived]
            | succ k' =>
              cases q with
              | nil => simp at hq
              | cons dq qr =>
                cases sub with
                | sleaf _ _ => simp [setRootSecret, isLeafDerived]
                | snode _ sl sr =>
                  have := (hz (dq :: qr) hq).1
                  cases dq <;> simpa [setRootSecret, isLeafDerived] using this
          cases dir
          · rcases ih (setRootSecret (2 * sVal + 1) l) rest hrest hl'_inv with ⟨hl_inv, hl_drv, hl_other⟩
            refine ⟨⟨⟨hl_inv.1, hr'_inv.1⟩, ?_⟩, ?_, ?_⟩
            · intro q hq
              cases q with
              | nil => simp at hq
              | cons dq qr =>
                have hqr : qr.length = k := by simp at hq; exact hq
                cases dq
                · simpa [deriveLeaf, isLeafDerived, ancestorSecretCount] using hl_inv.2 qr hqr
                · simpa [deriveLeaf, isLeafDerived, ancestorSecretCount] using hr'_inv.2 qr hqr
            · simpa [deriveLeaf, isLeafDerived] using hl_drv
            · intro q hq hne
              cases q with
              | nil => simp at hq
              | cons dq qr =>
                have hqr : qr.length = k := by simp at hq; exact hq
                cases dq
                · have hne' : qr ≠ rest := fun heq => hne (by subst heq; rfl)
                  have h1 := hl_other qr hqr hne'
                  have h2 := hdrv_setRoot (2 * sVal + 1) l qr hqr hl_zero
                  have h3 := (hl_zero qr hqr).1
                  simp [deriveLeaf, isLeafDerived, h1, h2, h3]
                · have h2 := hdrv_setRoot (2 * sVal + 2) r qr hqr hr_zero
                  have h3 := (hr_zero qr hqr).1
                  simp [deriveLeaf, isLeafDerived, h2, h3]
          · rcases ih (setRootSecret (2 * sVal + 2) r) rest hrest hr'_inv with ⟨hr_inv, hr_drv, hr_other⟩
            refine ⟨⟨⟨hl'_inv.1, hr_inv.1⟩, ?_⟩, ?_, ?_⟩
            · intro q hq
              cases q with
              | nil => simp at hq
              | cons dq qr =>
                have hqr : qr.length = k := by simp at hq; exact hq
                cases dq
                · simpa [deriveLeaf, isLeafDerived, ancestorSecretCount] using hl'_inv.2 qr hqr
                · simpa [deriveLeaf, isLeafDerived, ancestorSecretCount] using hr_inv.2 qr hqr
            · simpa [deriveLeaf, isLeafDerived] using hr_drv
            · intro q hq hne
              cases q with
              | nil => simp at hq
              | cons dq qr =>
                have hqr : qr.length = k := by simp at hq; exact hq
                cases dq
                · have h2 := hdrv_setRoot (2 * sVal + 1) l qr hqr hl_zero
                  have h3 := (hl_zero qr hqr).1
                  simp [deriveLeaf, isLeafDerived, h2, h3]
                · have hne' : qr ≠ rest := fun heq => hne (by subst heq; rfl)
                  have h1 := hr_other qr hqr hne'
                  have h2 := hdrv_setRoot (2 * sVal + 2) r qr hqr hr_zero
                  have h3 := (hr_zero qr hqr).1
                  simp [deriveLeaf, isLeafDerived, h1, h2, h3]

-- ============================================================================
-- Part 2: RFC 9420 §7.4–7.5 TreeKEM Copath Partition & Resolution Delivery
-- ============================================================================

/-- Check whether `pref` is a prefix of `p` (i.e., leaf `p` lies in subtree rooted at `pref`). -/
def isPrefix : Path → Path → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefix as bs

/-- Copath roots for a sender at leaf path `sender` (`sender.length = d`):
    every prefix `sender[0..i]` followed by the flipped bit `!sender[i]`. -/
def copathRoots : Path → List Path
  | [] => []
  | b :: rest => [!b] :: (copathRoots rest).map (fun p => b :: p)

/-- Count how many copath subtrees of `sender` contain leaf `q`. -/
def copathCoverCount (sender q : Path) : Nat :=
  (copathRoots sender).countP (fun r => isPrefix r q)

/-- Universal Theorem 3 (TreeKEM Copath Exclusion):
    The sender leaf NEVER lies in any of its own copath subtrees (`∀ sender : Path`). -/
theorem copath_excludes_sender (sender : Path) :
    copathCoverCount sender sender = 0 := by
  induction sender with
  | nil => simp [copathCoverCount, copathRoots]
  | cons b rest ih =>
    unfold copathCoverCount copathRoots
    simp only [List.countP_cons, List.countP_map]
    have hhead : isPrefix [!b] (b :: rest) = false := by cases b <;> simp [isPrefix]
    have hcomp : ((fun r => isPrefix r (b :: rest)) ∘ (fun p => b :: p)) = (fun p => isPrefix p rest) := by
      funext p
      simp [Function.comp, isPrefix]
    simp only [hhead, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hcomp]
    exact ih

/-- Universal Theorem 4 (TreeKEM Copath Exact Partition):
    For EVERY tree depth `d : Nat`, EVERY sender leaf `sender`, and EVERY OTHER leaf `q ≠ sender`,
    `q` lies in **EXACTLY ONE** copath subtree of `sender`! -/
theorem copath_exact_partition (d : Nat) :
    ∀ (sender q : Path),
      sender.length = d → q.length = d → q ≠ sender →
      copathCoverCount sender q = 1 := by
  induction d with
  | zero =>
    intro s q hs hq hne
    cases s with
    | cons _ _ => simp at hs
    | nil =>
      cases q with
      | cons _ _ => simp at hq
      | nil => exact False.elim (hne rfl)
  | succ k ih =>
    intro s q hs hq hne
    cases s with
    | nil => simp at hs
    | cons sb srest =>
      cases q with
      | nil => simp at hq
      | cons qb qrest =>
        have hsr : srest.length = k := by simp at hs; exact hs
        have hqr : qrest.length = k := by simp at hq; exact hq
        unfold copathCoverCount copathRoots
        simp only [List.countP_cons, List.countP_map]
        by_cases hbit : qb = sb
        · subst hbit
          have hne' : qrest ≠ srest := fun heq => hne (by subst heq; rfl)
          have hhead : isPrefix [!qb] (qb :: qrest) = false := by
            simp [isPrefix]
          have hcomp : ((fun r => isPrefix r (qb :: qrest)) ∘ (fun p => qb :: p)) =
              (fun p => isPrefix p qrest) := by
            funext p; simp [Function.comp, isPrefix]
          simp only [hhead, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hcomp]
          exact ih srest qrest hsr hqr hne'
        · have hnot : (!sb == qb) = true := by cases sb <;> cases qb <;> simp_all
          have hhead : isPrefix [!sb] (qb :: qrest) = true := by
            cases sb <;> cases qb <;> simp_all [isPrefix]
          have htail0 : ∀ l : List Path,
              l.countP ((fun r => isPrefix r (qb :: qrest)) ∘ (fun p => sb :: p)) = 0 := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ihx =>
              have hneq : (sb == qb) = false := by cases sb <;> cases qb <;> simp_all
              simp [Function.comp, isPrefix, hneq, ihx]
          simp [hhead, htail0]

/-- Binary RatchetTree model for RFC 9420 §7.4 `resolution` delivery theorem. -/
inductive RTree where
  | rleaf (present : Bool)
  | rnode (present : Bool) (unmerged : List Path) (left right : RTree)

def rFullDepth : Nat → RTree → Prop
  | 0, .rleaf _ => True
  | d + 1, .rnode _ _ l r => rFullDepth d l ∧ rFullDepth d r
  | _, _ => False

def leafPresent : RTree → Path → Bool
  | .rleaf p, [] => p
  | .rnode _ _ l r, dir :: rest => leafPresent (if dir then r else l) rest
  | _, _ => false

/-- Valid unmerged-leaf invariant on a `RatchetTree`: every entry in any present parent's
    `unmerged` list is a present leaf of length `d` in that subtree. -/
def validUnmerged : Nat → RTree → Prop
  | 0, .rleaf _ => True
  | d + 1, .rnode pres unmerged l r =>
    (pres = true → ∀ u ∈ unmerged, u.length = d + 1 ∧ leafPresent (.rnode pres unmerged l r) u = true) ∧
    validUnmerged d l ∧ validUnmerged d r
  | _, _ => False

/-- RFC 9420 §7.4 `resolution(x)`: returns paths relative to subtree root `t` that receive
    an HPKE ciphertext when encrypting to `t`. -/
def resolution : RTree → List Path
  | .rleaf true => [[]]
  | .rleaf false => []
  | .rnode true unmerged _ _ => [] :: unmerged
  | .rnode false _ l r =>
    (resolution l).map (fun p => false :: p) ++ (resolution r).map (fun p => true :: p)

/-- Universal Theorem 5a (TreeKEM Resolution Delivery Soundness + Unmerged Direct Coverage):
    In ANY full binary RatchetTree of ANY depth `d : Nat`:
    1. Every present leaf `q` has a receiving ancestor (or self) in `resolution t`.
    2. If `t` is a present parent node and `u ∈ unmerged`, then `u` ITSELF appears directly in
       `resolution t` (so unmerged leaves receive their own HPKE ciphertext!). -/
theorem resolution_covers_every_present_leaf (d : Nat) :
    ∀ (t : RTree) (q : Path),
      rFullDepth d t → q.length = d → leafPresent t q = true →
      ∃ r ∈ resolution t, isPrefix r q = true := by
  induction d with
  | zero =>
    intro t q hfull hq hpres
    cases q with
    | cons _ _ => simp at hq
    | nil =>
      cases t with
      | rnode _ _ _ _ => cases hfull
      | rleaf p =>
        simp [leafPresent] at hpres
        subst hpres
        exact ⟨[], by simp [resolution], by simp [isPrefix]⟩
  | succ k ih =>
    intro t q hfull hq hpres
    cases q with
    | nil => simp at hq
    | cons dir rest =>
      have hr : rest.length = k := by simp at hq; exact hq
      cases t with
      | rleaf _ => cases hfull
      | rnode pres unmerged l r =>
        rcases hfull with ⟨hfl, hfr⟩
        cases pres
        · cases dir
          · simp [leafPresent] at hpres
            rcases ih l rest hfl hr hpres with ⟨rnode, hmem, hpref⟩
            refine ⟨false :: rnode, ?_, ?_⟩
            · simp only [resolution, List.mem_append, List.mem_map]
              exact Or.inl ⟨rnode, hmem, rfl⟩
            · simp [isPrefix, hpref]
          · simp [leafPresent] at hpres
            rcases ih r rest hfr hr hpres with ⟨rnode, hmem, hpref⟩
            refine ⟨true :: rnode, ?_, ?_⟩
            · simp only [resolution, List.mem_append, List.mem_map]
              exact Or.inr ⟨rnode, hmem, rfl⟩
            · simp [isPrefix, hpref]
        · exact ⟨[], by simp [resolution], by simp [isPrefix]⟩

theorem resolution_includes_unmerged_directly (unmerged : List Path) (l r : RTree) (u : Path)
    (hu : u ∈ unmerged) : u ∈ resolution (.rnode true unmerged l r) := by
  simp [resolution, hu]

/-- RFC 9420 §7.4–7.5 Key-Ownership Predicate:
    Leaf `q` holds the private HPKE decryption key for node `r` inside subtree `t` iff:
    - `r = q` (its own leaf key, which every present leaf holds), OR
    - `r` is a present parent node strictly above `q` (`isPrefix r q = true`), AND `q` is NOT
      in `r`'s `unmerged` list (because unmerged leaves joined AFTER `r`'s key was generated!). -/
def ownsKey : RTree → Path → Path → Prop
  | .rleaf true, [], [] => True
  | .rnode true unmerged _ _, q, [] => q ∉ unmerged
  | .rnode true _ l r, dir :: rest, d2 :: rrest =>
    dir = d2 ∧ (if dir then ownsKey r rest rrest else ownsKey l rest rrest)
  | .rnode false _ l r, dir :: rest, d2 :: rrest =>
    dir = d2 ∧ (if dir then ownsKey r rest rrest else ownsKey l rest rrest)
  | _, _, _ => False

/-- Helper: every present leaf `q` owns its own leaf key (`ownsKey t q q`). -/
theorem ownsKey_self (d : Nat) :
    ∀ (t : RTree) (q : Path),
      rFullDepth d t → q.length = d → leafPresent t q = true →
      ownsKey t q q := by
  induction d with
  | zero =>
    intro t q hfull hq hpres
    cases q with
    | cons _ _ => simp at hq
    | nil =>
      cases t with
      | rnode _ _ _ _ => cases hfull
      | rleaf p =>
        simp [leafPresent] at hpres
        subst hpres
        trivial
  | succ k ih =>
    intro t q hfull hq hpres
    cases q with
    | nil => simp at hq
    | cons dir rest =>
      have hr : rest.length = k := by simp at hq; exact hq
      cases t with
      | rleaf _ => cases hfull
      | rnode pres unmerged l r =>
        rcases hfull with ⟨hfl, hfr⟩
        cases pres <;> cases dir
        · simp [leafPresent] at hpres
          exact ⟨rfl, ih l rest hfl hr hpres⟩
        · simp [leafPresent] at hpres
          exact ⟨rfl, ih r rest hfr hr hpres⟩
        · simp [leafPresent] at hpres
          exact ⟨rfl, ih l rest hfl hr hpres⟩
        · simp [leafPresent] at hpres
          exact ⟨rfl, ih r rest hfr hr hpres⟩

/-- Universal Theorem 5b (Key-Ownership Delivery Soundness — genuinely depends on `unmerged`!):
    For EVERY depth `d`, EVERY full binary `RTree t`, and EVERY present leaf `q`:
    there exists a receiving node `r ∈ resolution t` whose HPKE private key `q` ACTUALLY OWNS!
    (Deleting `unmerged` from `resolution` immediately breaks this proof, because an unmerged leaf
    `q ∈ unmerged` does NOT own the parent node `[]`!) -/
theorem resolution_delivers_to_owned_key (d : Nat) :
    ∀ (t : RTree) (q : Path),
      rFullDepth d t → q.length = d → leafPresent t q = true →
      ∃ r ∈ resolution t, ownsKey t q r := by
  induction d with
  | zero =>
    intro t q hfull hq hpres
    cases q with
    | cons _ _ => simp at hq
    | nil =>
      cases t with
      | rnode _ _ _ _ => cases hfull
      | rleaf p =>
        simp [leafPresent] at hpres
        subst hpres
        exact ⟨[], by simp [resolution], trivial⟩
  | succ k ih =>
    intro t q hfull hq hpres
    cases q with
    | nil => simp at hq
    | cons dir rest =>
      have hr : rest.length = k := by simp at hq; exact hq
      cases t with
      | rleaf _ => cases hfull
      | rnode pres unmerged l r =>
        rcases hfull with ⟨hfl, hfr⟩
        cases pres
        · cases dir
          · simp [leafPresent] at hpres
            rcases ih l rest hfl hr hpres with ⟨rnode, hmem, hown⟩
            refine ⟨false :: rnode, ?_, ⟨rfl, hown⟩⟩
            simp only [resolution, List.mem_append, List.mem_map]
            exact Or.inl ⟨rnode, hmem, rfl⟩
          · simp [leafPresent] at hpres
            rcases ih r rest hfr hr hpres with ⟨rnode, hmem, hown⟩
            refine ⟨true :: rnode, ?_, ⟨rfl, hown⟩⟩
            simp only [resolution, List.mem_append, List.mem_map]
            exact Or.inr ⟨rnode, hmem, rfl⟩
        · by_cases hunm : (dir :: rest) ∈ unmerged
          · exact ⟨dir :: rest, by simp [resolution, hunm],
              ownsKey_self (k + 1) (.rnode true unmerged l r) (dir :: rest) ⟨hfl, hfr⟩ hq hpres⟩
          · exact ⟨[], by simp [resolution], hunm⟩

/-- Extract the subtree rooted at `pref` inside `t`. -/
def subtreeAt : RTree → Path → Option RTree
  | t, [] => some t
  | .rnode _ _ l r, dir :: rest => subtreeAt (if dir then r else l) rest
  | .rleaf _, _ :: _ => none

/-- RFC 9420 §7.5 `filtered_copath(t, sender)`: keeps ONLY copath roots whose subtree has
    a non-empty `resolution`. -/
def filteredCopath (t : RTree) (sender : Path) : List Path :=
  (copathRoots sender).filter fun cp =>
    match subtreeAt t cp with
    | some sub => !(resolution sub).isEmpty
    | none => false

/-- Universal Theorem 5c (Filtered Direct/Copath Coverage + Owned-Key Delivery, F-22):
    In ANY full binary tree `t` of ANY depth `d`, for EVERY sender `s` and EVERY present peer
    `q ≠ s`, there exists a covering copath root `cp ∈ filteredCopath t s` with `isPrefix cp q = true`
    whose subtree `sub` resolves to a node `r ∈ resolution sub` whose HPKE key `q` ACTUALLY OWNS! -/
theorem filtered_copath_covers_every_present_peer (d : Nat) :
    ∀ (t : RTree) (s q : Path),
      rFullDepth d t → s.length = d → q.length = d → q ≠ s → leafPresent t q = true →
      ∃ cp ∈ filteredCopath t s, isPrefix cp q = true ∧
        ∃ sub, subtreeAt t cp = some sub ∧
          ∃ r ∈ resolution sub, ownsKey sub (q.drop cp.length) r := by
  induction d with
  | zero =>
    intro t s q _ hs hq hne _
    cases s with
    | cons _ _ => simp at hs
    | nil =>
      cases q with
      | cons _ _ => simp at hq
      | nil => exact False.elim (hne rfl)
  | succ k ih =>
    intro t s q hfull hs hq hne hpres
    cases s with
    | nil => simp at hs
    | cons sb srest =>
      cases q with
      | nil => simp at hq
      | cons qb qrest =>
        have hsr : srest.length = k := by simp at hs; exact hs
        have hqr : qrest.length = k := by simp at hq; exact hq
        cases t with
        | rleaf _ => cases hfull
        | rnode pres unmerged l r =>
          rcases hfull with ⟨hfl, hfr⟩
          by_cases hbit : qb = sb
          · subst hbit
            have hne' : qrest ≠ srest := fun heq => hne (by subst heq; rfl)
            cases qb
            · simp [leafPresent] at hpres
              rcases ih l srest qrest hfl hsr hqr hne' hpres with
                ⟨cp, hcp_mem, hcp_pref, sub, hsub, rn, hrn, hown⟩
              refine ⟨false :: cp, ?_, by simp [isPrefix, hcp_pref], sub, by simpa [subtreeAt] using hsub, rn, hrn, by simpa using hown⟩
              simp only [filteredCopath, List.mem_filter] at hcp_mem ⊢
              rcases hcp_mem with ⟨hcp_in, hcp_nonempty⟩
              refine ⟨?_, by simpa [subtreeAt] using hcp_nonempty⟩
              simp only [copathRoots, List.mem_cons, List.mem_map]
              exact Or.inr ⟨cp, hcp_in, rfl⟩
            · simp [leafPresent] at hpres
              rcases ih r srest qrest hfr hsr hqr hne' hpres with
                ⟨cp, hcp_mem, hcp_pref, sub, hsub, rn, hrn, hown⟩
              refine ⟨true :: cp, ?_, by simp [isPrefix, hcp_pref], sub, by simpa [subtreeAt] using hsub, rn, hrn, by simpa using hown⟩
              simp only [filteredCopath, List.mem_filter] at hcp_mem ⊢
              rcases hcp_mem with ⟨hcp_in, hcp_nonempty⟩
              refine ⟨?_, by simpa [subtreeAt] using hcp_nonempty⟩
              simp only [copathRoots, List.mem_cons, List.mem_map]
              exact Or.inr ⟨cp, hcp_in, rfl⟩
          · -- `qb = !sb`, so `[!sb]` is the covering copath root and its subtree contains present leaf `qrest`!
            have hqb : qb = !sb := by cases sb <;> cases qb <;> simp_all
            subst hqb
            cases sb
            · simp [leafPresent] at hpres
              rcases resolution_delivers_to_owned_key k r qrest hfr hqr hpres with ⟨rn, hrn, hown⟩
              have hne_res : (resolution r).isEmpty = false := by
                cases hres : resolution r with
                | nil => rw [hres] at hrn; cases hrn
                | cons _ _ => rfl
              refine ⟨[true], ?_, by simp [isPrefix], r, by simp [subtreeAt], rn, hrn, by simpa using hown⟩
              simp only [filteredCopath, copathRoots, List.mem_filter, List.mem_cons]
              exact ⟨Or.inl rfl, by simp [subtreeAt, hne_res]⟩
            · simp [leafPresent] at hpres
              rcases resolution_delivers_to_owned_key k l qrest hfl hqr hpres with ⟨rn, hrn, hown⟩
              have hne_res : (resolution l).isEmpty = false := by
                cases hres : resolution l with
                | nil => rw [hres] at hrn; cases hrn
                | cons _ _ => rfl
              refine ⟨[false], ?_, by simp [isPrefix], l, by simp [subtreeAt], rn, hrn, by simpa using hown⟩
              simp only [filteredCopath, copathRoots, List.mem_filter, List.mem_cons]
              exact ⟨Or.inl rfl, by simp [subtreeAt, hne_res]⟩

/-- Universal Theorem 5d (Blank-Leaf Exclusion):
    In ANY unmerged-valid `RatchetTree` of ANY depth `d : Nat`, NO blank leaf `q`
    (`leafPresent t q = false`) is EVER an element of `resolution t`! -/
theorem resolution_excludes_blank_leaves (d : Nat) :
    ∀ (t : RTree) (q : Path),
      rFullDepth d t → validUnmerged d t → q.length = d → leafPresent t q = false →
      q ∉ resolution t := by
  induction d with
  | zero =>
    intro t q hfull _ hq hblank
    cases q with
    | cons _ _ => simp at hq
    | nil =>
      cases t with
      | rnode _ _ _ _ => cases hfull
      | rleaf p =>
        simp [leafPresent] at hblank
        subst hblank
        simp [resolution]
  | succ k ih =>
    intro t q hfull hvu hq hblank
    cases q with
    | nil => simp at hq
    | cons dir rest =>
      have hr : rest.length = k := by simp at hq; exact hq
      cases t with
      | rleaf _ => cases hfull
      | rnode pres unmerged l r =>
        rcases hfull with ⟨hfl, hfr⟩
        rcases hvu with ⟨hvu_self, hvu_l, hvu_r⟩
        cases pres
        · simp only [resolution, List.mem_append, List.mem_map, not_or]
          constructor
          · rintro ⟨p, hp, heq⟩
            injection heq with hd hrest
            subst hd; subst hrest
            simp [leafPresent] at hblank
            exact ih l p hfl hvu_l hr hblank hp
          · rintro ⟨p, hp, heq⟩
            injection heq with hd hrest
            subst hd; subst hrest
            simp [leafPresent] at hblank
            exact ih r p hfr hvu_r hr hblank hp
        · simp only [resolution, List.mem_cons, not_or]
          constructor
          · intro heq; cases heq
          · intro hmem
            have hpres := (hvu_self rfl (dir :: rest) hmem).2
            rw [hblank] at hpres
            contradiction

end RmlsProtocol
