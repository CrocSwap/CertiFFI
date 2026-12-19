/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Runtime.Defs.Heap

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
set_option autoImplicit false

/-- The witness layout: no stack reservation, image or environment page in the toy window (the
heap witness needs only that the argument block avoids them). -/
def LW : CertiFFI.Card.Runtime.Layout := ⟨fun _ => False, fun _ => False, fun _ => False⟩

end CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
