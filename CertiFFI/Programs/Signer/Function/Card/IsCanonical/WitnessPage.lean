/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Page

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
set_option autoImplicit false

/-- The argument's limbs at the witness: `l0` is the seal record's saved LR, the rest 0. -/
def limbsW : List (BitVec 64) := [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.sealLR, 0, 0, 0, 0, 0, 0, 0]

/-- The witness state's saved LR at VA `8` (a seal offset `sealOff` gives it at `addr base sealOff`). -/
abbrev iscSealLR : BitVec 64 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.sealLR

end CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
