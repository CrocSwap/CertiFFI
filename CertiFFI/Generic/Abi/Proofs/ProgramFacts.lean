/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Abi.Defs.ProgramFacts
public import CertiFFI.Generic.Abi.Proofs.ImageStored
/-!
# Program facts at any base (D2087 pipeline P-a)

`ProgramFacts.Ok.code_at` moves the decided base-0 code fact to every load base. At `base`, the
image content at the card's `k`-th byte address `addr (card.start base) k` is `card.code[k]`
(`imageStored_shift`). Together with C's "image bytes unchanged", this gives the memory half of
`CodeAt`.
-/
@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Generic.Abi.ProgramFacts

/-- **The card's code is in the launched image, at any base.** -/
theorem Ok.code_at {p : ProgramFacts} (hp : p.Ok) (base : VA) (k : Nat)
    (h : k < p.card.code.length) :
    p.stored base (addr (p.card.start base) k) = some p.card.code[k] := by
  have ha : addr (p.card.start base) k = base + BitVec.ofNat 64 (p.card.entry + k) := by
    simp only [addr, Image.start, BitVec.ofNat_add, BitVec.add_assoc]
  rw [ha]
  unfold stored
  rw [imageStored_shift]
  exact hp.2.2.2.2.2.1 k h

end CertiFFI.Generic.Abi.ProgramFacts
