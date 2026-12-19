/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2Page
public import CertiFFI.Card.Bridge.UserView.Interface.Abi

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- The wrapped load base for a card at VA `0x80`: `0x80 - cardOff mod 2^64`. -/
def lbW (cardOff : Nat) : BitVec 64 := 0x80#64 - BitVec.ofNat 64 cardOff

/-- The seal record's saved LR at VA `8` (the witness state's). -/
abbrev sealLRW : BitVec 64 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.sealLR

/-- The state's saved LR is the image's seal marker at `lbW cardOff`. -/
abbrev SealAt (cardOff sealOff : Nat) : Prop := addr (lbW cardOff) sealOff = sealLRW

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
