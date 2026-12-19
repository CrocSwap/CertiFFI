/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Release IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The witness public set. -/
noncomputable def pubW : List Loc :=
  TwoRun.cyclePubP ++ [Loc.bBool .InGuardedPage, Loc.gpr ⟨1, by decide⟩]

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
