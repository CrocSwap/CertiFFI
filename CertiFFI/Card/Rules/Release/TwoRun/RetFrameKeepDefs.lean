/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Release.Export.InstructionData.TwoRun.RetOffDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.RetWord
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

/-- The readiness base: exactly the record's per-state facts. -/
def RetBase (s : State) : Prop :=
  StepReady s ∧ IsaWitness.Release.TwoRun.ProfOffInv s.regs ∧
    ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs

end CertiFFI.Card.Rules.Release.TwoRun.RetWord
