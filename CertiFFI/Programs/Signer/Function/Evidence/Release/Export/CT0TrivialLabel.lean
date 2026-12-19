/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Base.Interface.TwoRun

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The trivial label (no public locations, every state). -/
def trivLab : SLab := ⟨⟨[], fun _ => True, fun _ => True⟩, fun _ => True⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard
