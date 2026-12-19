/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetWordDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Release IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- RET's write footprint (`Release.TwoRun.RetWord.retFp`). -/
def retFp : Footprint := TwoRun.RetWord.retFp

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
