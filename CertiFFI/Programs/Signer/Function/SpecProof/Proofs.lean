/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Spec.Interface
/-!
# `lessThanBit` is the 256-bit unsigned comparison (Phase C lane 2, D1715)

`Words.lessThanBit_eq : lessThanBit a b = if a.toNat < b.toNat then 1 else 0`, by the 64-bit limb
borrow chain. `Word.borrowBit_eq` gives one limb: the MSB of the borrow formula is the borrow out of
`a - b`, by a case split on the operands' MSBs and `omega`. Each chain step `borrowBit x y |||
borrowBit (x - y) c` (with the incoming borrow `c ∈ {0, 1}`) is the lexicographic comparison of
(limb, lower value). No `decide` over `2^64` or `2^256`, no `bv_decide`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Spec
namespace Secp256k1
set_option autoImplicit false

/-! ## One limb -/

theorem msb_eq_le (x : BitVec 64) : x.msb = decide (2 ^ 63 ≤ x.toNat) := by
  rw [BitVec.msb_eq_decide]

/-- The MSB of the borrow formula is the borrow out of `a - b`. -/
theorem borrowFormula_msb (a b : BitVec 64) :
    (((~~~a) &&& b) ||| (((~~~a) ||| b) &&& (a - b))).msb = decide (a.toNat < b.toNat) := by
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not]
  rw [msb_eq_le a, msb_eq_le b, msb_eq_le (a - b), BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  generalize a.toNat = x at *
  generalize b.toNat = y at *
  by_cases h1 : 2 ^ 63 ≤ x <;> by_cases h2 : 2 ^ 63 ≤ y <;>
    by_cases h3 : 2 ^ 63 ≤ (2 ^ 64 - y + x) % 2 ^ 64 <;>
    by_cases h4 : x < y <;> simp only [h1, h2, h3, h4, decide_true, decide_false] <;>
    first | rfl | omega

theorem ushiftRight63 (x : BitVec 64) : x >>> 63 = if x.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, msb_eq_le]
  have := x.isLt
  split <;> simp_all <;> omega

theorem Word.borrowBit_eq (a b : UInt64) :
    Word.borrowBit a b = if a.toNat < b.toNat then 1 else 0 := by
  apply UInt64.toBitVec_inj.mp
  have hs : (Word.borrowBit a b).toBitVec = (((~~~a.toBitVec) &&& b.toBitVec) |||
      (((~~~a.toBitVec) ||| b.toBitVec) &&& (a.toBitVec - b.toBitVec))) >>> 63 := by
    simp [Word.borrowBit]
  rw [hs, ushiftRight63, borrowFormula_msb]
  by_cases h : a.toNat < b.toNat
  · have h' : a.toBitVec.toNat < b.toBitVec.toNat := h
    simp only [h', decide_true]; split <;> trivial
  · have h' : ¬ a.toBitVec.toNat < b.toBitVec.toNat := h
    simp only [h', decide_false]; split <;> trivial

/-! ## The chain -/

/-- Comparison of `(limb, lower)` pairs with lower values below `M`. -/
theorem lex_lt (x y la lb M : Nat) (ha : la < M) (hb : lb < M) :
    la + M * x < lb + M * y ↔ x < y ∨ (x = y ∧ la < lb) := by
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · have : M * (x + 1) ≤ M * y := Nat.mul_le_mul_left M h
    rw [Nat.mul_succ] at this
    constructor
    · intro; exact Or.inl h
    · intro; omega
  · constructor
    · intro hl; exact Or.inr ⟨rfl, by omega⟩
    · rintro (hl | ⟨-, hl⟩) <;> omega
  · have : M * (y + 1) ≤ M * x := Nat.mul_le_mul_left M h
    rw [Nat.mul_succ] at this
    constructor
    · intro; omega
    · rintro (hl | ⟨rfl, -⟩) <;> omega

theorem bit_or (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : UInt64) ||| (if q then 1 else 0)) = if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> decide

/-- The borrow out of `d - c` for an incoming borrow `c ∈ {0, 1}`. -/
theorem borrowBit_sub_bit (x y : UInt64) (c : Bool) :
    Word.borrowBit (x - y) (if c then 1 else 0) =
      if x.toNat = y.toNat ∧ c = true then 1 else 0 := by
  rw [Word.borrowBit_eq]
  have hx := x.toNat_lt; have hy := y.toNat_lt
  have hd : (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_sub]
  rw [hd]
  generalize x.toNat = X at *
  generalize y.toNat = Y at *
  cases c
  · have : ¬ (X = Y ∧ false = true) := by simp
    simp only [this] <;> rfl
  · by_cases h : X = Y
    · subst h
      have : (2 ^ 64 - X + X) % 2 ^ 64 < (1 : UInt64).toNat := by
        show (2 ^ 64 - X + X) % 2 ^ 64 < 1; omega
      simp only [↓reduceIte] at this ⊢
      simp only [this, and_self, ↓reduceIte] <;> rfl
    · have : ¬ (2 ^ 64 - Y + X) % 2 ^ 64 < (1 : UInt64).toNat := by
        show ¬ (2 ^ 64 - Y + X) % 2 ^ 64 < 1; omega
      simp only [↓reduceIte]
      simp only [this, h, false_and, ↓reduceIte] <;> rfl

/-- One chain step: the borrow out of limb `x - y` with an incoming borrow `[c]`. -/
theorem borrow_step (x y : UInt64) (c : Bool) :
    (Word.borrowBit x y ||| Word.borrowBit (x - y) (if c then 1 else 0)) =
      if x.toNat < y.toNat ∨ (x.toNat = y.toNat ∧ c = true) then 1 else 0 := by
  rw [Word.borrowBit_eq, borrowBit_sub_bit, bit_or]

theorem bit (q : Prop) [Decidable q] :
    (if q then (1 : UInt64) else 0) = if decide q then 1 else 0 := by
  by_cases h : q <;> simp [h]

/-- The four-limb lexicographic comparison is the comparison of the values. -/
theorem lex4 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) (ha0 : a0 < 2 ^ 64) (ha1 : a1 < 2 ^ 64)
    (ha2 : a2 < 2 ^ 64) (hb0 : b0 < 2 ^ 64) (hb1 : b1 < 2 ^ 64) (hb2 : b2 < 2 ^ 64) :
    (a3 < b3 ∨ a3 = b3 ∧ (a2 < b2 ∨ a2 = b2 ∧ (a1 < b1 ∨ a1 = b1 ∧ a0 < b0))) ↔
      a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 + 2 ^ 192 * a3 <
        b0 + 2 ^ 64 * b1 + 2 ^ 128 * b2 + 2 ^ 192 * b3 := by
  rw [← lex_lt a1 b1 a0 b0 (2 ^ 64) ha0 hb0,
    ← lex_lt a2 b2 (a0 + 2 ^ 64 * a1) (b0 + 2 ^ 64 * b1) (2 ^ 128) (by omega) (by omega),
    ← lex_lt a3 b3 (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2) (b0 + 2 ^ 64 * b1 + 2 ^ 128 * b2) (2 ^ 192)
      (by omega) (by omega)]

theorem Words.lessThanBit_eq (a b : Words) :
    Words.lessThanBit a b = if a.toNat < b.toNat then 1 else 0 := by
  unfold Words.lessThanBit Words.toNat
  dsimp only
  rw [Word.borrowBit_eq a.w0 b.w0, bit, borrow_step, bit, borrow_step, bit, borrow_step]
  simp only [decide_eq_true_eq]
  simp only [lex4 _ _ _ _ _ _ _ _ a.w0.toNat_lt a.w1.toNat_lt a.w2.toNat_lt b.w0.toNat_lt b.w1.toNat_lt
    b.w2.toNat_lt]

/-! ## The compiled data flow -/

/-- The compiler's per-limb borrow word `(d &&& (b ||| ~~~a)) ||| (b &&& ~~~a)`, `d = a - b`. -/
theorem compiledBorrow_msb (a b : BitVec 64) :
    (((a - b) &&& (b ||| ~~~a)).msb || (b &&& ~~~a).msb) = decide (a.toNat < b.toNat) := by
  rw [← borrowFormula_msb]
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not]
  cases a.msb <;> cases b.msb <;> cases (a - b).msb <;> rfl

/-- `asr #63` of a word is `0` or all ones, by its MSB. -/
theorem sshiftRight63 (m : BitVec 64) : m.sshiftRight 63 = if m.msb then -1#64 else 0#64 := by
  cases hm : m.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false hm, ushiftRight63, hm]; rfl
  · rw [BitVec.sshiftRight_eq_of_msb_true hm, ushiftRight63]
    have : (~~~m).msb = false := by rw [BitVec.msb_not, hm]; rfl
    rw [this]; rfl

/-- The compiler's incoming-borrow word: `msb ((d + (m asr 63)) &&& ~~~d)` is `d = 0 ∧ m.msb`. -/
theorem compiledCarry_msb (d m : BitVec 64) :
    ((d + m.sshiftRight 63) &&& ~~~d).msb = (decide (d.toNat = 0) && m.msb) := by
  rw [sshiftRight63]
  cases hm : m.msb
  · simp only [Bool.and_false, Bool.false_eq_true, ite_false]
    rw [BitVec.add_zero, BitVec.msb_and, BitVec.msb_not]
    cases d.msb <;> rfl
  · simp only [Bool.and_true, ite_true]
    rw [BitVec.msb_and, BitVec.msb_not, msb_eq_le, msb_eq_le d, BitVec.toNat_add]
    have hd := d.isLt
    have hn : (-1#64).toNat = 2 ^ 64 - 1 := rfl
    rw [hn]
    generalize d.toNat = D at *
    by_cases h0 : D = 0
    · subst h0; rfl
    · by_cases h1 : 2 ^ 63 ≤ D
      · simp only [h1, h0, decide_true, decide_false, Bool.not_true, Bool.and_false]
      · have : ¬ 2 ^ 63 ≤ (D + (2 ^ 64 - 1)) % 2 ^ 64 := by omega
        simp only [h1, h0, this, decide_false, Bool.false_and]

theorem msb_ushiftRight63 (x : BitVec 64) :
    x >>> 63 = (if x.msb then 1 else 0 : UInt64).toBitVec := by
  rw [ushiftRight63]; split <;> rfl

theorem sub_toNat_eq_zero (x y : UInt64) : (x.toBitVec - y.toBitVec).toNat = 0 ↔ x.toNat = y.toNat := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  rw [BitVec.toNat_sub]
  show (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 = 0 ↔ x.toNat = y.toNat
  omega

/-- (b): the compiled data flow returns the source's value on the limbs `a0..a3`, `b0..b3`. -/
theorem Words.lessThanBitFlow_eq (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) :
    Words.lessThanBitFlow a0.toBitVec a1.toBitVec a2.toBitVec a3.toBitVec
      b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec =
      (Words.lessThanBit ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩).toBitVec := by
  unfold Words.lessThanBitFlow
  dsimp only
  rw [msb_ushiftRight63, Words.lessThanBit_eq]
  congr 1
  simp only [BitVec.msb_or, compiledCarry_msb, compiledBorrow_msb, sub_toNat_eq_zero,
    UInt64.toNat_toBitVec, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold Words.toNat
  dsimp only
  simp only [lex4 _ _ _ _ _ _ _ _ a0.toNat_lt a1.toNat_lt a2.toNat_lt b0.toNat_lt b1.toNat_lt b2.toNat_lt]

/-- (a) on limbs: the card's spec value. -/
theorem Words.lessThanBit_limbs (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) :
    Words.lessThanBit ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ =
      if a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat <
          b0.toNat + 2 ^ 64 * b1.toNat + 2 ^ 128 * b2.toNat + 2 ^ 192 * b3.toNat then 1 else 0 :=
  Words.lessThanBit_eq _ _

/-! ## `Scalar.isCanonical` -/

/-- Packing two limbs below `2^32`: `lo + (hi <<< 32)` does not wrap. -/
theorem pack32_toNat (lo hi : UInt64) (hl : lo.toNat < 2 ^ 32) (hh : hi.toNat < 2 ^ 32) :
    (lo + (hi <<< (32 : UInt64))).toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
  have hs : (hi <<< (32 : UInt64)).toNat = hi.toNat * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft]
    have : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hs, Nat.mod_eq_of_lt (by omega)]
  omega

theorem lt_2_32_iff (x : UInt64) : (x < 4294967296) ↔ x.toNat < 2 ^ 32 := UInt64.lt_iff_toNat_lt

/-- `isCanonical` is "limbs below `2^32` and value below `n`" (the scalar group order). -/
theorem Scalar.isCanonical_iff (a : Scalar) :
    a.isCanonical = true ↔ a.LimbsBelow ∧ a.toNat < Words.scalarModulus.toNat := by
  unfold Scalar.isCanonical Scalar.LimbsBelow
  simp only [Bool.and_eq_true, decide_eq_true_eq, lt_2_32_iff, beq_iff_eq, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, hl⟩
    refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_⟩
    rw [Words.lessThanBit_eq] at hl
    split at hl
    · rename_i hlt
      unfold Words.toNat at hlt
      simp only [pack32_toNat _ _ h0 h1, pack32_toNat _ _ h2 h3, pack32_toNat _ _ h4 h5,
        pack32_toNat _ _ h6 h7] at hlt
      unfold Scalar.toNat Words.toNat; omega
    · cases hl
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, hlt⟩
    refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_⟩
    rw [Words.lessThanBit_eq, ite_eq_left_iff]
    intro hn; exfalso; apply hn
    unfold Words.toNat
    simp only [pack32_toNat _ _ h0 h1, pack32_toNat _ _ h2 h3, pack32_toNat _ _ h4 h5,
      pack32_toNat _ _ h6 h7]
    unfold Scalar.toNat Words.toNat at hlt; omega

/-- `isCanonical` as a `Bool` equation. -/
theorem Scalar.isCanonical_eq (a : Scalar) :
    a.isCanonical = decide (a.LimbsBelow ∧ a.toNat < Words.scalarModulus.toNat) := by
  rw [Bool.eq_iff_iff, Scalar.isCanonical_iff, decide_eq_true_iff]

/-! ## `isCanonical`: the compiled flow -/

theorem hiMask_eq_zero (x : BitVec 64) :
    x &&& 0xffffffff00000000#64 = 0#64 ↔ x.toNat < 2 ^ 32 := by
  have split : x = (x &&& 0xffffffff00000000#64) ||| (x &&& 0x00000000ffffffff#64) := by
    rw [← BitVec.and_or_distrib_left]
    have : (0xffffffff00000000#64 ||| 0x00000000ffffffff#64) = BitVec.allOnes 64 := by decide
    rw [this, BitVec.and_allOnes]
  have lo : (x &&& 0x00000000ffffffff#64).toNat = x.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_and]
    have : (0x00000000ffffffff#64).toNat = 2 ^ 32 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h
    rw [split, h, BitVec.zero_or, lo]
    exact Nat.mod_lt _ (by decide)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    have hx : x.toNat = x.toNat &&& (2 ^ 32 - 1) := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
    rw [hx, Nat.and_assoc]
    have : (2 ^ 32 - 1) &&& (0xffffffff00000000#64).toNat = 0 := by decide
    rw [this, Nat.and_zero]; rfl

theorem pack_or (lo hi : BitVec 64) (h : lo.toNat < 2 ^ 32) :
    lo ||| (hi <<< 32) = lo + (hi <<< 32) := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases h32 : i < 32
  · simp [h32]
  · have hb : lo.getLsbD i = false := by
      rw [BitVec.getLsbD]; apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hb]

theorem limbOr_hi_eq_zero (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 64) :
    Scalar.limbOr l0 l1 l2 l3 l4 l5 l6 l7 &&& 0xffffffff00000000#64 = 0#64 ↔
      l0.toNat < 2 ^ 32 ∧ l1.toNat < 2 ^ 32 ∧ l2.toNat < 2 ^ 32 ∧ l3.toNat < 2 ^ 32 ∧
        l4.toNat < 2 ^ 32 ∧ l5.toNat < 2 ^ 32 ∧ l6.toNat < 2 ^ 32 ∧ l7.toNat < 2 ^ 32 := by
  unfold Scalar.limbOr
  simp only [BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff, hiMask_eq_zero]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2, h3⟩, ⟨h4, h5⟩, h6⟩, h7⟩; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨⟨⟨⟨h0, h1⟩, h2, h3⟩, ⟨h4, h5⟩, h6⟩, h7⟩

/-- Segment 0 computes `limbOr`. -/
theorem Scalar.isCanonicalSeg0_eq (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 64) :
    Scalar.isCanonicalSeg0 l0 l1 l2 l3 l4 l5 l6 l7 = Scalar.limbOr l0 l1 l2 l3 l4 l5 l6 l7 := rfl

theorem pack_toBitVec (lo hi : UInt64) (hl : lo.toNat < 2 ^ 32) :
    lo.toBitVec ||| hi.toBitVec <<< 32 = (lo + (hi <<< (32 : UInt64))).toBitVec := by
  rw [pack_or _ _ hl, UInt64.toBitVec_add, UInt64.toBitVec_shiftLeft]
  rfl

/-- The spec-level flow returns the source's `isCanonical`, as `1`/`0`. -/
theorem Scalar.isCanonicalFlow_eq (a : Scalar) :
    Scalar.isCanonicalFlow a.l0.toBitVec a.l1.toBitVec a.l2.toBitVec a.l3.toBitVec a.l4.toBitVec
      a.l5.toBitVec a.l6.toBitVec a.l7.toBitVec = if a.isCanonical then 1#64 else 0#64 := by
  unfold Scalar.isCanonicalFlow
  have hc : a.isCanonical = (decide a.LimbsBelow && (Words.lessThanBit
      ⟨a.l0 + (a.l1 <<< (32 : UInt64)), a.l2 + (a.l3 <<< (32 : UInt64)),
        a.l4 + (a.l5 <<< (32 : UInt64)), a.l6 + (a.l7 <<< (32 : UInt64))⟩
      Words.scalarModulus == 1)) := by
    unfold Scalar.isCanonical Scalar.LimbsBelow
    simp only [lt_2_32_iff, Bool.and_assoc, Bool.decide_and]
  rw [hc]
  by_cases hL : a.LimbsBelow
  · have hz := (limbOr_hi_eq_zero _ _ _ _ _ _ _ _).mpr hL
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hL
    simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [pack_toBitVec _ _ h0, pack_toBitVec _ _ h2, pack_toBitVec _ _ h4, pack_toBitVec _ _ h6,
      Words.lessThanBitFlow_eq]
    have hd : decide a.LimbsBelow = true := decide_eq_true ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [hd, Bool.true_and]
    by_cases hr : Words.lessThanBit
        ⟨a.l0 + (a.l1 <<< (32 : UInt64)), a.l2 + (a.l3 <<< (32 : UInt64)),
          a.l4 + (a.l5 <<< (32 : UInt64)), a.l6 + (a.l7 <<< (32 : UInt64))⟩
        Words.scalarModulus = 1
    · simp only [hr, beq_self_eq_true] <;> rfl
    · have hr' : (Words.lessThanBit
          ⟨a.l0 + (a.l1 <<< (32 : UInt64)), a.l2 + (a.l3 <<< (32 : UInt64)),
            a.l4 + (a.l5 <<< (32 : UInt64)), a.l6 + (a.l7 <<< (32 : UInt64))⟩
          Words.scalarModulus).toBitVec ≠ 1#64 := fun h => hr (UInt64.toBitVec_inj.mp h)
      simp only [hr', hr, ↓reduceIte, beq_iff_eq] <;> rfl
  · have hz : ¬ (Scalar.limbOr a.l0.toBitVec a.l1.toBitVec a.l2.toBitVec a.l3.toBitVec
        a.l4.toBitVec a.l5.toBitVec a.l6.toBitVec a.l7.toBitVec &&& 0xffffffff00000000#64 = 0#64) :=
      fun h => hL ((limbOr_hi_eq_zero _ _ _ _ _ _ _ _).mp h)
    have hd : decide a.LimbsBelow = false := decide_eq_false hL
    simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte, hd, Bool.false_and] <;> rfl

/-! ## `isCanonical`: composing the segments -/

/-- The fast path: when a high half is set, segment 0 does not branch and the result is `0`. -/
theorem Scalar.isCanonical_fast (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 64)
    (h : Scalar.isCanonicalSeg0 l0 l1 l2 l3 l4 l5 l6 l7 &&& 0xffffffff00000000#64 ≠ 0#64) :
    Scalar.isCanonicalFlow l0 l1 l2 l3 l4 l5 l6 l7 = 0#64 := by
  unfold Scalar.isCanonicalFlow
  rw [Scalar.isCanonicalSeg0_eq] at h
  simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]

/-- Segment 3 passes `lessThanBit`'s result through to `x20` on every release path. -/
theorem Scalar.isCanonicalSeg3_fst (r p : BitVec 64) (rc : BitVec 32) :
    (Scalar.isCanonicalSeg3 r p rc).1 = r := by
  by_cases h1 : rc = 1#32 <;> by_cases h2 : rc.slt 2#32 <;> by_cases h0 : rc = 0#32 <;>
    simp [Scalar.isCanonicalSeg3, Scalar.isCanonicalSeg3Cold, h1, h2, h0]

/-- The slow path: segments 1-4 with `lessThanBit`'s result `r` from its flow on segment 1's packed
words and `scalarModulus` return `isCanonicalFlow`, whatever the release path. -/
theorem Scalar.isCanonical_slow (l0 l1 l2 l3 l4 l5 l6 l7 sp x19 x20 x21 x22 x23 x29 x30 : BitVec 64)
    (p sp' v19 v20 v21 v22 v23 v29 v30 : BitVec 64) (rc : BitVec 32)
    (h : Scalar.isCanonicalSeg0 l0 l1 l2 l3 l4 l5 l6 l7 &&& 0xffffffff00000000#64 = 0#64) :
    let s1 := Scalar.isCanonicalSeg1 l0 l1 l2 l3 l4 l5 l6 l7 sp x19 x20 x21 x22 x23 x29 x30
    let r := Words.lessThanBitFlow s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2.1
      Words.scalarModulus.w0.toBitVec Words.scalarModulus.w1.toBitVec
      Words.scalarModulus.w2.toBitVec Words.scalarModulus.w3.toBitVec
    (Scalar.isCanonicalSeg4 (Scalar.isCanonicalSeg3 r p rc).1 sp' v19 v20 v21 v22 v23 v29 v30).1 =
      Scalar.isCanonicalFlow l0 l1 l2 l3 l4 l5 l6 l7 := by
  intro s1 r
  rw [Scalar.isCanonicalSeg0_eq] at h
  have h3 : (Scalar.isCanonicalSeg3 r p rc).1 = r := Scalar.isCanonicalSeg3_fst r p rc
  unfold Scalar.isCanonicalSeg4
  rw [h3]
  unfold Scalar.isCanonicalFlow
  simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

/-- Segment 2 stores segment 1's packed words at `p + 8 .. p + 32` (the M2 binding to
`lessThanBit`'s argument object). -/
theorem Scalar.isCanonicalSeg2_fields (p x20 x21 x22 x23 base : BitVec 64) (h : BitVec 16)
    (g m : BitVec 64) :
    (Scalar.isCanonicalSeg2 p x20 x21 x22 x23 base h g m).2.2.2 =
      [(p + 8, 64, x20), (p + 16, 64, x21), (p, 32, 1#64), (p + 4, 32, h.zeroExtend 64),
        (p + 24, 64, x22), (p + 32, 64, x23)] := rfl

end Secp256k1
end CertiFFI.Programs.Signer.Spec
end
