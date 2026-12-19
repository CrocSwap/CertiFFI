/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetWordDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Release IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The SPE query's reads (`UserView.SpeQuery.speReads`). -/
def speReads : List Loc := IsaWitness.Std.UserView.SpeQuery.speReads

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
