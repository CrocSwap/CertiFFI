/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StoreMapValue
public import CertiFFI.Card.Entry.CallSafety.LoopBitfield
public import CertiFFI.Card.Walk.RevWord

/-! Byte reversal of an array element. `REV` of a register becomes the plain term `reverse32` or `reverse64`. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.StoreLoop
set_option autoImplicit false

/-- The four bytes in the opposite order. `++` puts its left side at the high end. The form `( :)` lets Lean compute
the width from the parts. Otherwise it looks for a conversion from 8 to 32 bits and can run out of time. -/
def reverse32 (x : BitVec 32) : BitVec 32 :=
  (x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 :)

/-- The eight bytes in the opposite order. -/
def reverse64 (x : BitVec 64) : BitVec 64 :=
  (x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++
   x.extractLsb' 32 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 56 8 :)

/-- Byte `j`, counted from the low end. -/
theorem reverse32_byte (x : BitVec 32) (j : Nat) (hj : j < 4) :
    (reverse32 x).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (3 - j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold reverse32
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  repeat' first | omega | split
  all_goals first
    | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
    | (congr 1; omega)

/-- Byte `j`, counted from the low end. -/
theorem reverse64_byte (x : BitVec 64) (j : Nat) (hj : j < 8) :
    (reverse64 x).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (7 - j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold reverse64
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  repeat' first | omega | split
  all_goals first
    | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
    | (congr 1; omega)

/-- Words are equal when all their bytes are. -/
private theorem byBytes {n : Nat} {x y : BitVec (8 * n)}
    (h : ∀ j < n, x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 8), decide_true, Bool.true_and,
    Nat.div_add_mod] at e
  exact e

namespace Low

private theorem word32 (x : BitVec 32) : CertiFFI.Card.Walk.revWord x = reverse32 x :=
  byBytes (n := 4) fun j hj => (CertiFFI.Card.Walk.revWord_byte x j hj).trans (reverse32_byte x j hj).symm

/-- One step of the fold in the instruction's definition. -/
private def lane (x : BitVec 64) (a b : Nat) (y : BitVec 64) : BitVec 64 :=
  (~~~(((BitVec.allOnes 8).zeroExtend 64) <<< b) &&& y) ||| (((x.extractLsb' a 8).zeroExtend 64) <<< b)

private theorem lane_bit (x y : BitVec 64) (a b i : Nat) (hi : i < 64) :
    (lane x a b y).getLsbD i = if b ≤ i ∧ i < b + 8 then x.getLsbD (a + (i-b)) else y.getLsbD i := by
  unfold lane
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb']
  by_cases h : i < b
  · simp [h, hi, Nat.not_le.mpr h]
  by_cases t : i < b + 8
  · simp [h, hi, t, Nat.le_of_not_lt h, show i-b < 64 by omega, show i-b < 8 by omega]
  · simp [h, hi, t, show i-b < 64 by omega, show ¬ i-b < 8 by omega]

private def word (x : BitVec 64) : BitVec 64 :=
  lane x 56 0 (lane x 48 8 (lane x 40 16 (lane x 32 24 (lane x 24 32 (lane x 16 40 (lane x 8 48 (lane x 0 56 0)))))))

private theorem word_byte (x : BitVec 64) (j : Nat) (hj : j < 8) :
    (word x).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (7 - j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, word,
    lane_bit _ _ _ _ _ (show 8 * j + i < 64 by omega)]
  repeat' first | omega | split
  all_goals congr 1 <;> omega

private theorem value32 (x : BitVec 64) :
    Scalar.reverseValue false x = (CertiFFI.Card.Walk.revWord (x.setWidth 32)).setWidth 64 := rfl
private theorem value64 (x : BitVec 64) : Scalar.reverseValue true x = word x := rfl

/-- REV of a W register, seen at any width. The upper half of the register is zero. -/
theorem rev32 {k : Nat} {x : BitVec 64} {p : BitVec 32} (h : k ≤ 64) (hx : x.setWidth 32 = p) :
    (Scalar.reverseValue false x).setWidth k = (reverse32 p).setWidth k := by
  rw [value32, hx, word32, BitVec.setWidth_setWidth_of_le _ h]

/-- REV of an X register, seen at any width. -/
theorem rev64 {k : Nat} {x p : BitVec 64} (hx : x.setWidth 64 = p) :
    (Scalar.reverseValue true x).setWidth k = (reverse64 p).setWidth k := by
  rw [value64, ← hx, BitVec.setWidth_eq,
    show word x = reverse64 x from byBytes (n := 8) fun j hj => (word_byte x j hj).trans (reverse64_byte x j hj).symm]

end Low
end CertiFFI.Card.Entry.CallSafety.StoreLoop
end
