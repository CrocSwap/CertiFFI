/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrameV1
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
open CertiFFI.Card.Rules.Std.Cycle
set_option linter.unusedSectionVars false
set_option autoImplicit false


/-- The low halves of all Z registers and the extra user state for the v2 ABI. -/
def Saved (s t : State) : Prop :=
  (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    ExtraKept s.regs t.regs


end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
