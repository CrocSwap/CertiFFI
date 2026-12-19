/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
public import CertiFFI.Card.Bridge.Arch.Interface.Translate.Equiv
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.GprLoadAccess
set_option autoImplicit false

/-- An EL0 GPR load's translation access. -/
theorem accessOf_load (tag : Bool) (D : AccessDescriptor) (r : Regs) :
    accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true = ⟨false, true, false, true⟩ := by
  simp [accessOf, Mem.accGPR0, Mem.accGPR]
  decide

end CertiFFI.Card.Rules.Release.Export.GprLoadAccess
