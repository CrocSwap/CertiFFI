/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Cond
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.KitL1BitsM

/-! Flags of a 64-bit unsigned compare with a strictly lower left operand, and the two
conditions that read them. -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Walk.Lower
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

theorem bit1 (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have := b.isLt
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem flagC (n z c v : BitVec 1) : Sail.BitVec.extractLsb (n +++ z +++ c +++ v) 1 1 = c := by
  rcases bit1 n with rfl | rfl <;> rcases bit1 z with rfl | rfl <;>
    rcases bit1 c with rfl | rfl <;> rcases bit1 v with rfl | rfl <;> decide

theorem flagZ (n z c v : BitVec 1) : Sail.BitVec.extractLsb (n +++ z +++ c +++ v) 2 2 = z := by
  rcases bit1 n with rfl | rfl <;> rcases bit1 z with rfl | rfl <;>
    rcases bit1 c with rfl | rfl <;> rcases bit1 v with rfl | rfl <;> decide

/-- `SUBS x, y` with `x < y` unsigned: not zero, and no carry out. -/
theorem subs (x y : BitVec 64) (h : x.toNat < y.toNat) :
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 2 2 = 0#1 ∧
      Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry x (~~~y) 1#1).2 1 1 = 0#1 := by
  rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagC, flagZ]
  have hy := y.isLt
  constructor
  · have nz : ArmFull.Functions.IsZero (x + ~~~y + (1#1).setWidth 64) = false := by
      change (x + ~~~y + (1#1).setWidth 64 == 0#64) = false
      exact beq_false_of_ne (by intro c; bv_omega)
    rw [nz]
    rfl
  · have e : ((x + ~~~y + (1#1).setWidth 64).toNat : Int) = (x.toNat : Int) + (~~~y).toNat +
        (1#1).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_left e]

/-- `B.EQ` does not hold when `Z = 0`. -/
theorem notEq (p : ProcState) (h : p.Z = 0#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 p = false := by
  rw [KitL1.holds_nzcv, h]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.C with hc | hc <;>
    rcases bit1 p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

/-- `B.CC` holds when `C = 0`. -/
theorem carryClear (p : ProcState) (h : p.C = 0#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 3#4 p = true := by
  rw [KitL1.holds_nzcv, h]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
    rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide

end CertiFFI.Card.Walk.Lower
end
