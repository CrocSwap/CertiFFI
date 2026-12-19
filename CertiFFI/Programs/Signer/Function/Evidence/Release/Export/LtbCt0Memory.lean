/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Secret
public import CertiFFI.Card.Tests.State.W11.RamDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- Physical memory: W11's table pages; the code page holds the card and the two objects. -/
def byteK (k : Bool) (x : Nat) : BitVec 8 :=
  if x / 4096 = 32 then secByte k (x % 4096) else CertiFFI.Card.Tests.State.W11.byte x

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
