/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessPage

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (pageByte)
set_option autoImplicit false

/-- The code page with the secret: `a`'s low limb byte at `0x08`, `b`'s at `0x48`. -/
def secByte (k : Bool) (o : Nat) : BitVec 8 :=
  if o = 0x08 then (if k then 1#8 else 0#8)
  else if o = 0x48 then (if k then 0#8 else 1#8)
  else pageByte o

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
