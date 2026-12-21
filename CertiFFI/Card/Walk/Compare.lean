/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Counter
public import CertiFFI.Card.Walk.OpStep

/-! Unsigned branches after a word comparison. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Counter
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.KitL1
open OpStep
set_option autoImplicit false

private theorem carryBit (n z c v : BitVec 1) :
    Sail.BitVec.extractLsb (n +++ z +++ c +++ v) 1 1 = c := by
  change (n +++ z +++ c +++ v).extractLsb' 1 1 = c
  rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
  exact BitVec.extractLsb'_append_eq_right

theorem carry32 (a b : BitVec 32) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 1 1 =
      BitVec.ofBool (decide (b.toNat ≤ a.toNat)) := by
  rw [awc32_flags, carryBit]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not,
    show (1#1).toNat = 1 by decide]
  split
  · rw [decide_eq_false (by omega)]
    rfl
  · rw [decide_eq_true (by omega)]
    rfl

theorem unsigned32 (a b : BitVec 32) :
    let fl := (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2
    condHolds 3#4 fl = decide (a.toNat < b.toNat) ∧
    condHolds 8#4 fl = decide (b.toNat < a.toNat) ∧
    condHolds 9#4 fl = decide (a.toNat ≤ b.toNat) := by
  let fl := (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2
  have tests : ∀ v : BitVec 4,
      let cv := Sail.BitVec.extractLsb v 1 1
      let zv := Sail.BitVec.extractLsb v 2 2
      condHolds 3#4 v = (!(cv == 1#1)) ∧
      condHolds 8#4 v = ((cv == 1#1) && !(zv == 1#1)) ∧
      condHolds 9#4 v = (!((cv == 1#1) && !(zv == 1#1))) := by decide +kernel
  dsimp only
  rw [(tests fl).1, (tests fl).2.1, (tests fl).2.2]
  unfold fl
  rw [carry32, sub32]
  rcases Nat.lt_trichotomy a.toNat b.toNat with h|h|h
  · simp [h, Nat.not_le.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.le_of_lt h]
  · rw [BitVec.eq_of_toNat_eq h]
    simp
  · simp [h, Nat.not_le.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h), (Nat.le_of_lt h),
      beq_false_of_ne (show a ≠ b by intro he; subst a; omega)]

theorem compare32 (x : Forms.AddSubImm.Fields) (u : UserRegs) (sf : x.sf ≠ 1#1) :
    let fl := (addSubImmU true x u).2
    let a := (op64U x.Rn u).setWidth 32
    let b := Forms.AddSubImm.immOf32 x.imm12 x.sh
    condHolds 3#4 fl = decide (a.toNat < b.toNat) ∧
    condHolds 8#4 fl = decide (b.toNat < a.toNat) ∧
    condHolds 9#4 fl = decide (a.toNat ≤ b.toNat) := by
  rw [addSubImmU, ite_eq_right sf]
  exact unsigned32 _ _

end CertiFFI.Card.Walk.Counter
end
