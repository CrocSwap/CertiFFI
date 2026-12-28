/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The RET closure record with BRBE absent (`Release.TwoRun.RetBrbeF.RetStepInvF`). -/
def RetStepInvF (I : State → Prop) : Prop := IsaWitness.Release.TwoRun.RetBrbeF.RetStepInvF I

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
