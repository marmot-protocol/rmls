/-
  Universal Lean 4 formal verification of RFC 9420 §2.1 variable-length integer
  (varint) encoding, decoding, canonicality, and non-minimal rejection
  (mirrors `src/codec.rs`). Zero `sorry`, zero custom axioms.
-/

namespace RmlsCodec

/-- Maximum RFC 9420 §2.1 30-bit varint (`2^30 - 1`). -/
def maxVarint : Nat := 1073741823

/-- Encode a natural number as an RFC 9420 §2.1 varint byte list (bytes in `0..255`). -/
def encodeVarint (v : Nat) : Option (List Nat) :=
  if v < 64 then
    some [v]
  else if v < 16384 then
    let b0 := 64 + (v / 256)
    let b1 := v % 256
    some [b0, b1]
  else if v ≤ maxVarint then
    let b0 := 128 + (v / 16777216)
    let b1 := (v / 65536) % 256
    let b2 := (v / 256) % 256
    let b3 := v % 256
    some [b0, b1, b2, b3]
  else
    none

/-- Decode an RFC 9420 §2.1 varint from a byte list (each byte `< 256`),
    strictly rejecting non-minimal encodings and the forbidden 8-byte prefix (`0xc0..0xff`). -/
def decodeVarint : List Nat → Option (Nat × List Nat)
  | [] => none
  | b0 :: rest =>
    let prefixBits := b0 / 64
    if prefixBits = 0 then
      some (b0 % 64, rest)
    else if prefixBits = 1 then
      match rest with
      | b1 :: tail =>
        let v := (b0 % 64) * 256 + b1
        if v < 64 then none else some (v, tail)
      | [] => none
    else if prefixBits = 2 then
      match rest with
      | b1 :: b2 :: b3 :: tail =>
        let v := (b0 % 64) * 16777216 + b1 * 65536 + b2 * 256 + b3
        if v < 16384 then none else some (v, tail)
      | _ => none
    else
      none

/-- Predicate asserting every element of a byte list is a valid `u8` (`< 256`). -/
def validBytes (bs : List Nat) : Prop :=
  ∀ b ∈ bs, b < 256

-- ============================================================================
-- Universal Theorems (proved for ALL natural numbers, zero `sorry`)
-- ============================================================================

/-- Every encoded byte is a valid `u8` (`< 256`). -/
theorem encodeVarint_validBytes (v : Nat) (bs : List Nat)
    (h : encodeVarint v = some bs) : validBytes bs := by
  unfold encodeVarint maxVarint at h
  split at h
  · injection h with h; subst h
    intro b hb; simp at hb; omega
  · split at h
    · injection h with h; subst h
      intro b hb; simp at hb; rcases hb with rfl | rfl <;> omega
    · split at h
      · injection h with h; subst h
        intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> omega
      · contradiction

/-- Values above `2^30 - 1` are universally rejected by `encodeVarint`. -/
theorem encodeVarint_overflow_none (v : Nat) (h : v > maxVarint) :
    encodeVarint v = none := by
  unfold encodeVarint maxVarint at *
  have h1 : ¬ (v < 64) := by omega
  have h2 : ¬ (v < 16384) := by omega
  have h3 : ¬ (v ≤ 1073741823) := by omega
  simp [h1, h2, h3]

/-- Universal roundtrip theorem: for EVERY `v ≤ 2^30 - 1` and ANY trailing bytes `tail`,
    encoding `v` and decoding recovers `(v, tail)` identically! -/
theorem decode_encode_roundtrip (v : Nat) (hv : v ≤ maxVarint) (tail : List Nat) :
    ∃ bs, encodeVarint v = some bs ∧ decodeVarint (bs ++ tail) = some (v, tail) := by
  unfold encodeVarint maxVarint at *
  by_cases h1 : v < 64
  · refine ⟨[v], ?_, ?_⟩
    · simp [h1]
    · simp only [List.cons_append, List.nil_append, decodeVarint]
      have hp : v / 64 = 0 := by omega
      have hm : v % 64 = v := by omega
      simp [hp, hm]
  · by_cases h2 : v < 16384
    · refine ⟨[64 + v / 256, v % 256], ?_, ?_⟩
      · simp [h1, h2]
      · simp only [List.cons_append, List.nil_append, decodeVarint]
        have hp : (64 + v / 256) / 64 = 1 := by omega
        have hm : (64 + v / 256) % 64 = v / 256 := by omega
        have hre : (v / 256) * 256 + v % 256 = v := by omega
        simp [hp, hm, hre, h1]
    · refine ⟨[128 + v / 16777216, (v / 65536) % 256, (v / 256) % 256, v % 256], ?_, ?_⟩
      · simp [h1, h2, hv]
      · simp only [List.cons_append, List.nil_append, decodeVarint]
        have hp : (128 + v / 16777216) / 64 = 2 := by omega
        have hm : (128 + v / 16777216) % 64 = v / 16777216 := by omega
        have hre : (v / 16777216) * 16777216 + ((v / 65536) % 256) * 65536 +
                   ((v / 256) % 256) * 256 + v % 256 = v := by omega
        simp [hp, hm, hre, h2]

/-- Universal canonicality (bijection): ANY valid byte sequence that decodes cleanly to `(v, [])`
    MUST be byte-for-byte equal to `encodeVarint v`! (Zero malleable/non-canonical representations.) -/
theorem decode_canonical_unique (bs : List Nat) (v : Nat)
    (hb : validBytes bs)
    (hd : decodeVarint bs = some (v, [])) :
    v ≤ maxVarint ∧ encodeVarint v = some bs := by
  cases bs with
  | nil => simp [decodeVarint] at hd
  | cons b0 rest =>
    have hb0 : b0 < 256 := hb b0 (by simp)
    unfold decodeVarint at hd
    by_cases hp0 : b0 / 64 = 0
    · simp only [hp0, ↓reduceIte] at hd
      injection hd with hpair
      have hv : b0 % 64 = v := congrArg Prod.fst hpair
      have hr : rest = [] := congrArg Prod.snd hpair
      subst hr
      have hv_lt : v < 64 := by omega
      constructor
      · unfold maxVarint; omega
      · unfold encodeVarint; simp [hv_lt]; omega
    · by_cases hp1 : b0 / 64 = 1
      · simp [hp1] at hd
        cases rest with
        | nil => contradiction
        | cons b1 tail =>
          have hb1 : b1 < 256 := hb b1 (by simp)
          dsimp only at hd
          by_cases hlt : b0 % 64 * 256 + b1 < 64
          · simp [hlt] at hd
          · simp only [hlt, ↓reduceIte] at hd
            injection hd with hpair
            have hv : (b0 % 64) * 256 + b1 = v := congrArg Prod.fst hpair
            have ht : tail = [] := congrArg Prod.snd hpair
            subst ht
            have hv_lo : ¬ (v < 64) := by omega
            have hv_hi : v < 16384 := by omega
            constructor
            · unfold maxVarint; omega
            · unfold encodeVarint; simp [hv_lo, hv_hi]; constructor <;> omega
      · by_cases hp2 : b0 / 64 = 2
        · simp [hp2] at hd
          cases rest with
          | nil => contradiction
          | cons b1 r1 =>
            cases r1 with
            | nil => contradiction
            | cons b2 r2 =>
              cases r2 with
              | nil => contradiction
              | cons b3 tail =>
                have hb1 : b1 < 256 := hb b1 (by simp)
                have hb2 : b2 < 256 := hb b2 (by simp)
                have hb3 : b3 < 256 := hb b3 (by simp)
                dsimp only at hd
                by_cases hlt : b0 % 64 * 16777216 + b1 * 65536 + b2 * 256 + b3 < 16384
                · simp [hlt] at hd
                · simp only [hlt, ↓reduceIte] at hd
                  injection hd with hpair
                  have hv : (b0 % 64) * 16777216 + b1 * 65536 + b2 * 256 + b3 = v :=
                    congrArg Prod.fst hpair
                  have ht : tail = [] := congrArg Prod.snd hpair
                  subst ht
                  have hv_lo1 : ¬ (v < 64) := by omega
                  have hv_lo2 : ¬ (v < 16384) := by omega
                  have hv_max : v ≤ maxVarint := by unfold maxVarint; omega
                  constructor
                  · exact hv_max
                  · unfold encodeVarint
                    simp [hv_lo1, hv_lo2, hv_max]
                    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
        · simp [hp0, hp1, hp2] at hd

/-- Forbidden 8-byte varint prefix (`0xc0..0xff`) is universally rejected. -/
theorem decode_rejects_8byte_prefix (b0 : Nat) (rest : List Nat)
    (h : b0 ≥ 192) (hb : b0 < 256) :
    decodeVarint (b0 :: rest) = none := by
  unfold decodeVarint
  have h0 : b0 / 64 ≠ 0 := by omega
  have h1 : b0 / 64 ≠ 1 := by omega
  have h2 : b0 / 64 ≠ 2 := by omega
  simp [h0, h1, h2]

/-- Non-minimal 2-byte varint (`v < 64`) is universally rejected. -/
theorem decode_rejects_nonminimal_2byte (b1 : Nat) (tail : List Nat) (h : b1 < 64) :
    decodeVarint (64 :: b1 :: tail) = none := by
  unfold decodeVarint
  simp [h]

/-- Non-minimal 4-byte varint (`v < 16384`) is universally rejected. -/
theorem decode_rejects_nonminimal_4byte (b2 b3 : Nat) (tail : List Nat)
    (h2 : b2 < 64) (h3 : b3 < 256) :
    decodeVarint (128 :: 0 :: b2 :: b3 :: tail) = none := by
  unfold decodeVarint
  have hlt : b2 * 256 + b3 < 16384 := by omega
  simp [hlt]

end RmlsCodec
