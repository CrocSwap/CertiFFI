/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetWordDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Release IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- A single-run RET step's frame (`Release.TwoRun.RetWord.RetFrame`). -/
def RetFrame (s t : State) : Prop := TwoRun.RetWord.RetFrame s t

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
