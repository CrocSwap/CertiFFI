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

theorem Words.lessThanBit_eq (a b : Words) :
    Words.lessThanBit a b = if a.toNat < b.toNat then 1 else 0 := by
  have ha0 := a.w0.toNat_lt; have ha1 := a.w1.toNat_lt; have ha2 := a.w2.toNat_lt
  have hb0 := b.w0.toNat_lt; have hb1 := b.w1.toNat_lt; have hb2 := b.w2.toNat_lt
  have bit : ∀ q : Prop, [Decidable q] → (if q then (1 : UInt64) else 0) = if decide q then 1 else 0 := by
    intro q _; by_cases h : q <;> simp [h]
  have l1 := lex_lt a.w1.toNat b.w1.toNat a.w0.toNat b.w0.toNat (2 ^ 64) ha0 hb0
  have l2 := lex_lt a.w2.toNat b.w2.toNat (a.w0.toNat + 2 ^ 64 * a.w1.toNat)
    (b.w0.toNat + 2 ^ 64 * b.w1.toNat) (2 ^ 128) (by omega) (by omega)
  have l3 := lex_lt a.w3.toNat b.w3.toNat (a.w0.toNat + 2 ^ 64 * a.w1.toNat + 2 ^ 128 * a.w2.toNat)
    (b.w0.toNat + 2 ^ 64 * b.w1.toNat + 2 ^ 128 * b.w2.toNat) (2 ^ 192) (by omega) (by omega)
  unfold Words.lessThanBit Words.toNat
  dsimp only
  rw [Word.borrowBit_eq a.w0 b.w0, bit, borrow_step, bit, borrow_step, bit, borrow_step]
  simp only [decide_eq_true_eq]
  simp only [← l1, ← l2, ← l3]

end Secp256k1
end CertiFFI.Programs.Signer.Spec
end
