/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetWordDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Release IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The RET word's closure record (`Release.TwoRun.RetWord.RetStepInv`). -/
def RetStepInv (I : State → Prop) : Prop := TwoRun.RetWord.RetStepInv I

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
