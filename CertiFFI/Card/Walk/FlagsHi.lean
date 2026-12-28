/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.FlagsHi
public import CertiFFI.Card.Walk.Lower
public import IsaWitness.Release.Export.KitL1Cond
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.KitL1BitsM

/-! Flags of a 64-bit unsigned compare with a strictly lower left operand, and the two
conditions that read them. -/
open IsaWitness.Release.Export.Walk.Lower (bit1)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Walk.Lower
set_option autoImplicit false

/-- `B.EQ` holds when `Z = 1`. -/
theorem eqTaken (p : ProcState) (h : p.Z = 1#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 p = true := by
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv, h]
  rcases bit1 p.N with hn | hn <;> rcases bit1 p.C with hc | hc <;>
    rcases bit1 p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

end CertiFFI.Card.Walk.Lower
end
