/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ExtrRev

/-! Data result of a word-sized byte reversal, in load order. -/
open IsaWitness.Release.Export.KitL1 (onGpr rd32G)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Forms.Impl.Forms.Reversal
set_option autoImplicit false

def revLane (x : BitVec 32) (a b : Nat) (y : BitVec 32) : BitVec 32 :=
  (~~~(((BitVec.allOnes 8).zeroExtend 32) <<< b) &&& y) |||
    (((x.extractLsb' a 8).zeroExtend 32) <<< b)

def revWord (x : BitVec 32) : BitVec 32 :=
  revLane x 24 0 (revLane x 16 8 (revLane x 8 16 (revLane x 0 24 0)))

open CertiFFI.Card.Rules.Release.Export.KitL1 in
theorem revWord_value (rn : BitVec 5) (g : Vector (BitVec 64) 31) :
    Byte.value .W32 rn (onGpr g) = (revWord (rd32G rn g)).setWidth 64 := rfl

private theorem lane_bit (x y : BitVec 32) (a b i : Nat) (hi : i < 32) :
    (revLane x a b y).getLsbD i =
      if b ≤ i ∧ i < b + 8 then x.getLsbD (a + (i-b)) else y.getLsbD i := by
  change ((~~~(((BitVec.allOnes 8).zeroExtend 32) <<< b) &&& y) |||
    (((x.extractLsb' a 8).zeroExtend 32) <<< b)).getLsbD i = _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb']
  by_cases h : i < b
  · simp [h, hi, Nat.not_le.mpr h]
  by_cases t : i < b + 8
  · simp [h, hi, t, Nat.le_of_not_lt h, show i-b < 32 by omega, show i-b < 8 by omega]
  · simp [h, hi, t, show i-b < 32 by omega, show ¬ i-b < 8 by omega]

private theorem append_bit {n : Nat} (x : BitVec n) (y : BitVec 8) (i : Nat) :
    (BitVec.append x y).getLsbD i = if i < 8 then y.getLsbD i else x.getLsbD (i-8) :=
  BitVec.getLsbD_append ..

theorem word_byte (a b c d : BitVec 8) (j : Nat) (hj : j < 4) :
    (BitVec.append (BitVec.append (BitVec.append d c) b) a).extractLsb' (8 * j) 8 =
      if j = 0 then a else if j = 1 then b else if j = 2 then c else d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, append_bit]
  repeat' first | omega | rfl | split
  all_goals congr 1 <;> omega

theorem rev32_bytes (a b c d : BitVec 8) :
    revWord (BitVec.append (BitVec.append (BitVec.append d c) b) a) =
      BitVec.append (BitVec.append (BitVec.append a b) c) d := by
  let x : BitVec 32 := BitVec.append (BitVec.append (BitVec.append d c) b) a
  change revLane x 24 0 (revLane x 16 8 (revLane x 8 16 (revLane x 0 24 0))) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lane_bit _ _ _ _ i hi]
  simp only [x, append_bit]
  repeat' first | omega | rfl | split
  all_goals congr 1 <;> omega

theorem revWord_byte (x : BitVec 32) (j : Nat) (hj : j < 4) :
    (revWord x).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (3 - j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, revWord,
    lane_bit _ _ _ _ _ (show 8 * j + i < 32 by omega)]
  repeat' first | omega | split
  all_goals congr 1 <;> omega

end CertiFFI.Card.Walk
end
