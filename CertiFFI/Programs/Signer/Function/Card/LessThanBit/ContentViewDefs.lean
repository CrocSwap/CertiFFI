/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import OSWitness.Contract.Spec

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (O : OSContract)

/-- Code bytes of word `j` in the content view. -/
def CodeWordC (k : O.K) (u : UserSide) (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8) : Prop :=
  O.space.content k u pc = some b0 ∧ O.space.content k u (pc + 1) = some b1 ∧
    O.space.content k u (pc + 2) = some b2 ∧ O.space.content k u (pc + 3) = some b3

/-- **XC, code half**: the card's 35 code words in the content view. -/
def CodeC (base : BitVec 64) (k : O.K) (u : UserSide) : Prop :=
  ∀ j, j < 35 → CodeWordC O k u (base + BitVec.ofNat 64 (4 * j)) (cb j 0) (cb j 1) (cb j 2) (cb j 3)

/-- **XC, data half**: the two limb objects in the content view. -/
def DataC (pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : O.K) (u : UserSide) : Prop :=
  ∀ i, i < 32 →
    O.space.content k u (pa + 8 + BitVec.ofNat 64 i) = some (limbByte a0 a1 a2 a3 i) ∧
    O.space.content k u (pb + 8 + BitVec.ofNat 64 i) = some (limbByte b0 b1 b2 b3 i)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
