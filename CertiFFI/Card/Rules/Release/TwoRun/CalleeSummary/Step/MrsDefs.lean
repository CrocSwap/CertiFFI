/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The EL2 fine-grained trap of an EL0 `TPIDR_EL0` read cannot fire. -/
def FgtTpidrOff (r : Regs) : Prop :=
  IsaWitness.Std.SimdAccess.el2At r = false ∨
    (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) +++
      _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r)) = 0b11#2

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
