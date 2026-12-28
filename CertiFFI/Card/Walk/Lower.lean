/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.Lower
public import IsaWitness.Release.Export.KitL1Cond
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.KitL1BitsM

/-! Flags of a 64-bit unsigned compare with a strictly lower left operand, and the two
conditions that read them. -/
open IsaWitness.Release.Export.Walk.Lower (bit1)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Walk.Lower
set_option autoImplicit false

/-- `B.EQ` does not hold when `Z = 0`. -/
theorem notEq (p : ProcState) (h : p.Z = 0#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 p = false := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv, h]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.C with hc | hc <;>
    rcases bit1 p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

/-- `B.CC` holds when `C = 0`. -/
theorem carryClear (p : ProcState) (h : p.C = 0#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 3#4 p = true := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv, h]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.Z with hz | hz <;>
    rcases bit1 p.V with hv | hv <;> rw [hn, hz, hv] <;> decide

end CertiFFI.Card.Walk.Lower
end
