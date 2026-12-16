/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit
public import CertiFFI.Programs.Signer.Spec.Proofs
/-!
# `lessThanBit`: the card's result in spec terms (D1746 M1b, B2)

The Generic card `CertiFFI.Generic.Card.LessThanBit.card` states X0 as its own `flow` of the limbs
(C-generic: a Generic module does not cite a program's spec). Here:

* `flow_eq`: the spec's compiled data flow `Secp256k1.Words.lessThanBitFlow` is the card's `flow`
  (`rfl`: both are the same 35-instruction formula).
* `x0_spec`: any conclusion "X0 = flow of the limbs" becomes "X0 = `lessThanBit a b`" for the two
  `Words` objects (`Spec.Proofs.Words.lessThanBitFlow_eq`), so the card's conclusion reads in spec
  terms: X0 is `1` iff `a.toNat < b.toNat` (`Words.lessThanBit_eq`).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.LessThanBit
open CertiFFI.Programs.Signer.Spec
set_option autoImplicit false

theorem flow_eq (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    Secp256k1.Words.lessThanBitFlow a0 a1 a2 a3 b0 b1 b2 b3 =
      CertiFFI.Generic.Card.LessThanBit.flow a0 a1 a2 a3 b0 b1 b2 b3 := rfl

/-- The card's conclusion in spec terms: X0 is `lessThanBit a b` of the two objects' limbs. -/
theorem x0_spec {α : Type} (P : α → Prop) (x0 : α → BitVec 64) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64)
    (h : ∃ t, P t ∧ x0 t = CertiFFI.Generic.Card.LessThanBit.flow a0.toBitVec a1.toBitVec
      a2.toBitVec a3.toBitVec b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec) :
    ∃ t, P t ∧ x0 t = (Secp256k1.Words.lessThanBit ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩).toBitVec := by
  obtain ⟨t, hp, hx⟩ := h
  exact ⟨t, hp, by rw [hx, ← flow_eq]; exact Secp256k1.Words.lessThanBitFlow_eq _ _ _ _ _ _ _ _⟩

end CertiFFI.Programs.Signer.Function.LessThanBit
