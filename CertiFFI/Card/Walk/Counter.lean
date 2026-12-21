/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Flags32

/-! The zero flag of a subtract-immediate operation at either width.
These equations also apply to compare-immediate, where the result is discarded. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Counter
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.KitL1
set_option autoImplicit false

private theorem zeroBit (n z c v : BitVec 1) :
    Sail.BitVec.extractLsb (n +++ z +++ c +++ v) 2 2 = z := by
  change (n +++ z +++ c +++ v).extractLsb' 2 1 = z
  rw [BitVec.extractLsb'_append_eq_of_le (by decide),
    BitVec.extractLsb'_append_eq_of_le (by decide)]
  exact BitVec.extractLsb'_append_eq_right

theorem sub32 (a b : BitVec 32) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 2 2 = BitVec.ofBool (a == b) := by
  rw [awc32_flags, zeroBit]
  have diff : a + ~~~b + (1#1).setWidth 32 = a - b := by bv_omega
  rw [diff]
  change (if (a - b == 0#32) then 1#1 else 0#1) = _
  by_cases eq : a = b
  · subst b
    simp
  · have ne : a - b ≠ 0#32 := by bv_omega
    rw [beq_false_of_ne ne, beq_false_of_ne eq]
    rfl

theorem sub64 (a b : BitVec 64) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 2 2 = BitVec.ofBool (a == b) := by
  change Sail.BitVec.extractLsb
    (ArmFull.Functions.AddWithCarry a (Forms.AddSubImm.opnd2 true b) (Forms.AddSubImm.cin true)).2 2 2 = _
  rw [sub64_flags, zeroBit]
  by_cases eq : a = b
  · subst b
    simp
  · have ne : a - b ≠ 0 := by bv_omega
    rw [beq_false_of_ne ne, beq_false_of_ne eq]

theorem subsImm32 (x : Forms.AddSubImm.Fields) (u : UserRegs) (sf : x.sf ≠ 1#1) :
    Sail.BitVec.extractLsb (addSubImmU true x u).2 2 2 =
      BitVec.ofBool (BitVec.setWidth 32 (op64U x.Rn u) == Forms.AddSubImm.immOf32 x.imm12 x.sh) := by
  rw [addSubImmU, ite_eq_right sf]
  exact sub32 _ _

theorem subsImm64 (x : Forms.AddSubImm.Fields) (u : UserRegs) (sf : x.sf = 1#1) :
    Sail.BitVec.extractLsb (addSubImmU true x u).2 2 2 =
      BitVec.ofBool (op64U x.Rn u == Forms.AddSubImm.immOf x.imm12 x.sh) := by
  rw [addSubImmU, ite_eq_left sf]
  exact sub64 _ _

/-- A positive 32-bit trip count with exactly k further back edges. -/
theorem countdown (x : Forms.AddSubImm.Fields) (u : UserRegs) (k : Nat)
    (sf : x.sf ≠ 1#1) (imm : Forms.AddSubImm.immOf32 x.imm12 x.sh = 1#32)
    (count : (BitVec.setWidth 32 (op64U x.Rn u)).toNat = k+1) :
    (addSubImmU true x u).1 = BitVec.ofNat 64 k ∧
    Sail.BitVec.extractLsb (addSubImmU true x u).2 2 2 = BitVec.ofBool (k == 0) := by
  rw [addSubImmU_val32 _ _ _ sf, subsImm32 _ _ sf, imm]
  constructor
  · change ((BitVec.setWidth 32 (op64U x.Rn u) - 1#32).setWidth 64) = _
    have hb := (BitVec.setWidth 32 (op64U x.Rn u)).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, count, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, count]
    simp

/-- A full-width compare against an exclusive end offset. -/
theorem compareEnd (x : Forms.AddSubImm.Fields) (u : UserRegs) (limit step k : Nat)
    (sf : x.sf = 1#1) (imm : (Forms.AddSubImm.immOf x.imm12 x.sh).toNat = limit)
    (offset : (op64U x.Rn u).toNat + step * k = limit) (pos : 0 < step) :
    Sail.BitVec.extractLsb (addSubImmU true x u).2 2 2 = BitVec.ofBool (k == 0) := by
  rw [subsImm64 _ _ sf]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, imm, ← offset]
  simp [Nat.mul_eq_zero, Nat.ne_of_gt pos]

/-- NE selects the back edge exactly while iterations remain. -/
theorem branch_ne (u : UserRegs) (k : Nat) (hz : u.z = BitVec.ofBool (k == 0)) :
    holdsU 1#4 u = (k != 0) := by
  change (!(u.z == 1#1)) = _
  rw [hz]
  cases k <;> rfl

end CertiFFI.Card.Walk.Counter
end
