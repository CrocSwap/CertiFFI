/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ViewBytes

open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView.Abi
set_option autoImplicit false

variable (cardOff : Nat)

/-- The lessThanBit card in the image: entry offset `cardOff`, 140 bytes. -/
def imgR : Image := ⟨cardOff, 140, codeBytes⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
