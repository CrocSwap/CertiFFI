/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ViewBytes

open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- The witness image: the card's 140 code bytes at entry offset 0. -/
def imgW : Image := ⟨0, 140, codeBytes⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
