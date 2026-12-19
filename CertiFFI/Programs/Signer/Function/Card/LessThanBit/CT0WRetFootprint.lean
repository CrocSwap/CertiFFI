/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetFootprint

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WRet
open ArmFull IsaWitness.Std IsaWitness.ModelIface.Model CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
set_option autoImplicit false

/-- The `retFp` entries in `Bank_BitVec_64`. -/
def retFp64 : List Bank_BitVec_64 :=
  retFp.filterMap fun l => match l with
    | .bBitVec_64 R => some R
    | _ => none

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WRet
