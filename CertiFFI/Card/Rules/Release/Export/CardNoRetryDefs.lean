/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.SeeClean

@[expose] public section

open IsaWitness.Std IsaWitness.Std.Cycle

namespace CertiFFI.Card.Rules.Release.Export.CardNoRetry
set_option autoImplicit false

/-- The per-word check: a word's classified form (if any) is not a SEE raiser. Decidable, for a
kernel check of a card's words. -/
def NonRaiserWord (w : BitVec 32) : Bool :=
  (classifyForm w).all (fun f => decide (f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18))

end CertiFFI.Card.Rules.Release.Export.CardNoRetry
end
