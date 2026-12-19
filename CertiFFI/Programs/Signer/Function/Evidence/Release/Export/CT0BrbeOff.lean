/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetWordDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.Release IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- BRBE recording off at EL0 (`ModelIface.Arch.BranchProfOff.BrbeOffR`). -/
def BrbeOffR (r : Regs) : Prop := IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR r

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
