/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

/-- The card's code and data bytes (the VAs `Fc`). -/
def InFc (base pa pb : BitVec 64) (va : BitVec 64) : Prop :=
  (∃ j, j < 140 ∧ va = base + BitVec.ofNat 64 j) ∨
    (∃ i, i < 32 ∧ (va = pa + 8 + BitVec.ofNat 64 i ∨ va = pb + 8 + BitVec.ofNat 64 i))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
