/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit
public import CertiFFI.Programs.Signer.Spec.Interface
/-!
# `lessThanBit`: the card's result in spec terms (D1746 M1b, B2)

The comparison card `CertiFFI.Programs.Signer.Function.Card.LessThanBit.card` states X0 as its own `flow` of the limbs
(C-generic: a framework module does not cite a program's spec). Here:

* `flow_eq`: the spec's compiled data flow `Secp256k1.Words.lessThanBitFlow` is the card's `flow`
  (`rfl`: both are the same 35-instruction formula).
* The step to `lessThanBit a b` (X0 is `1` iff `a.toNat < b.toNat`) is the Spec lane's
  `Spec.Proofs.Words.lessThanBitFlow_eq` composed with `flow_eq`. C-thin keeps it out of this lane
  (a cross-lane import must be an Interface module); it belongs to the Spec lane or the join.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.LessThanBit
open CertiFFI.Programs.Signer.Spec
set_option autoImplicit false

theorem flow_eq (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    Secp256k1.Words.lessThanBitFlow a0 a1 a2 a3 b0 b1 b2 b3 =
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.flow a0 a1 a2 a3 b0 b1 b2 b3 := rfl

end CertiFFI.Programs.Signer.Function.LessThanBit
