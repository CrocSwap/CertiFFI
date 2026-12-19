/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
set_option autoImplicit false

/-- `cyclePubP` without `x0` and `x8`..`x14`. -/
noncomputable def retPubW : List Loc :=
  cyclePubP.filter fun
    | .gpr i => !(i.val = 0 || (8 ≤ i.val && i.val ≤ 14))
    | _ => true

/-- `RET X30`'s fields. -/
def retX30 : Impl.Forms.Branch.RET.data.Fields := { Rn := 30#5 }

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWord
