/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Lower
public import CertiFFI.Card.Rules.Release.Export.KitL1Cond
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.KitL1BitsM

/-! Flags of a 64-bit unsigned compare with a strictly lower left operand, and the two
conditions that read them. -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Walk.Lower
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- `SUBS x, y` with `y < x` unsigned: not zero, and carry out. -/
theorem subsHigher (x y : BitVec 64) (h : y.toNat < x.toNat) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 2 2 = 0#1 ∧
      Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 1 1 = 1#1 := by
  rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagC, flagZ]
  have hx := x.isLt
  constructor
  · have nz : ArmFull.Functions.IsZero (x + ~~~y + (1#1).setWidth 64) = false := by
      change (x + ~~~y + (1#1).setWidth 64 == 0#64) = false
      exact beq_false_of_ne (by intro c; bv_omega)
    rw [nz]
    rfl
  · have e : ¬ ((x + ~~~y + (1#1).setWidth 64).toNat : Int) = (x.toNat : Int) + (~~~y).toNat +
        (1#1).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right e]

/-- `B.CC` does not hold when `C = 1`. -/
theorem carrySet (p : ProcState) (h : p.C = 1#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 3#4 p = false := by
  rw [KitL1.holds_nzcv, h]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
    rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide

/-- `B.NE` holds when `Z = 0`. -/
theorem neTaken (p : ProcState) (h : p.Z = 0#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 p = true := by
  rw [KitL1.holds_nzcv, h]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.C with hc | hc <;>
    rcases bit1 p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

/-- `B.NE` does not hold when `Z = 1`. -/
theorem neFall (p : ProcState) (h : p.Z = 1#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 p = false := by
  rw [KitL1.holds_nzcv, h]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.C with hc | hc <;>
    rcases bit1 p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

/-- `SUBS x, x`: zero. -/
theorem subsSame (x : BitVec 64) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~x) 1#1).2 2 2 = 1#1 := by
  rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagZ]
  have z : ArmFull.Functions.IsZero (x + ~~~x + (1#1).setWidth 64) = true := by
    change (x + ~~~x + (1#1).setWidth 64 == 0#64) = true
    exact beq_iff_eq.mpr (by bv_omega)
  rw [z]
  rfl

/-- `B.EQ` holds when `Z = 1`. -/
theorem eqTaken (p : ProcState) (h : p.Z = 1#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 p = true := by
  rw [KitL1.holds_nzcv, h]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.C with hc | hc <;>
    rcases bit1 p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

end CertiFFI.Card.Walk.Lower
end
