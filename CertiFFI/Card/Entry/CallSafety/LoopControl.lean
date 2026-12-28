/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Loop
public import IsaWitness.Release.Export.Walk.Counter

/-! Link a decoded counter test to the forward iteration index.
A compare sees the updated counter. A subtract-and-test sees the previous
counter and produces both the updated value and the flags. -/
open IsaWitness.Release.Export.KitL1 (addSubImmU addSubImmU_val64 op64U)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitL1
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Std.UserView
set_option autoImplicit false

variable {n i : Nat}

theorem zero64 (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31)
    (count : g[r.toNat].toNat = n) : cbzIsZero 1#1 r g = (n == 0) := by
  unfold cbzIsZero Branch.Compare.operand Branch.Compare.gprValue Branch.Compare.size
    IsaWitness.Release.Export.KitL1.onGpr ArmFull.Functions.IsZero Sail.BitVec.castWidth
  simp only [show (1#1 == 1#1) = true by decide, ↓reduceIte, hr, ↓reduceDIte]
  change (BitVec.setWidth 64 g[r.toNat] == 0#64) = _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj]
  simp [count]

theorem zero32 (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31)
    (count : (BitVec.setWidth 32 g[r.toNat]).toNat = n) :
    cbzIsZero 0#1 r g = (n == 0) := by
  unfold cbzIsZero Branch.Compare.operand Branch.Compare.gprValue Branch.Compare.size
    IsaWitness.Release.Export.KitL1.onGpr ArmFull.Functions.IsZero Sail.BitVec.castWidth
  simp only [show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte, hr, ↓reduceDIte]
  change (BitVec.setWidth 32 g[r.toNat] == 0#32) = _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, count]
  rfl

private theorem more (hi : i < n) :
    (n - (i+1) != 0) = decide (i + 1 < n) := by
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem countdown64 (x : AddSubImm.Fields) (u : UserRegs) (hi : i < n)
    (sf : x.sf = 1#1) (imm : AddSubImm.immOf x.imm12 x.sh = 1#64)
    (count : (op64U x.Rn u).toNat = n - i) :
    (addSubImmU true x u).1 = BitVec.ofNat 64 (n - (i+1)) ∧
    condHolds 1#4 (addSubImmU true x u).2 = decide (i+1 < n) := by
  constructor
  · rw [addSubImmU_val64 _ _ _ sf, imm]
    change op64U x.Rn u - 1#64 = _
    have := (op64U x.Rn u).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, count, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [← more hi]
    unfold condHolds
    apply IsaWitness.Release.Export.Walk.Counter.branch_ne
    change Sail.BitVec.extractLsb (addSubImmU true x u).2 2 2 = _
    rw [IsaWitness.Release.Export.Walk.Counter.subsImm64 _ _ sf, imm]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, count, BitVec.toNat_ofNat]
    omega

theorem countdown32 (x : AddSubImm.Fields) (u : UserRegs) (hi : i < n)
    (sf : x.sf ≠ 1#1) (imm : AddSubImm.immOf32 x.imm12 x.sh = 1#32)
    (count : (BitVec.setWidth 32 (op64U x.Rn u)).toNat = n - i) :
    (addSubImmU true x u).1 = BitVec.ofNat 64 (n - (i+1)) ∧
    condHolds 1#4 (addSubImmU true x u).2 = decide (i+1 < n) := by
  have h := IsaWitness.Release.Export.Walk.Counter.countdown x u (n - (i+1)) sf imm (by omega)
  rw [← more hi]
  exact ⟨h.1, IsaWitness.Release.Export.Walk.Counter.branch_ne _ _ h.2⟩

theorem compare64 (x : AddSubImm.Fields) (u : UserRegs) (first step : Nat)
    (hi : i < n) (pos : 0 < step) (sf : x.sf = 1#1)
    (limit : (AddSubImm.immOf x.imm12 x.sh).toNat = first + step * n)
    (count : (op64U x.Rn u).toNat = first + step * (i+1)) :
    condHolds 1#4 (addSubImmU true x u).2 = decide (i+1 < n) := by
  rw [← more hi]
  unfold condHolds
  apply IsaWitness.Release.Export.Walk.Counter.branch_ne
  apply IsaWitness.Release.Export.Walk.Counter.compareEnd x u _ step _ sf limit _ pos
  rw [count, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hi]

end CertiFFI.Card.Entry.CallSafety.Loop
end
