/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Release.Export.ReadReadyView
set_option autoImplicit false

/-- At the cycle start u, each readable byte has the specified content and a Normal leaf.
An absent byte makes no assertion about the data or the current leaf. -/
def LimbR (u : State) (p w0 w1 w2 w3 : BitVec 64) : Prop :=
  ∀ i < 32,
    let x := p + 8 + BitVec.ofNat 64 i
    (el0ReadByte? u x = some (limbByte w0 w1 w2 w3 i) ∧ NormalLeaf u x) ∨
    el0ReadByte? u x = none

/-- The code byte is correct whenever fetchable. Execute-only pages would need a
different rule. The content view itself stays with the OS contract. -/
def CodeR (base : BitVec 64) (u : State) : Prop :=
  ∀ j < 35, ∀ i < 4,
    let x := base + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i
    (el0FetchPA? u x).isSome → el0ReadByte? u x = some (cb j i)

def XViewR (base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (s : State) : Prop :=
  CodeR base (seeReset s) ∧ IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s) ∧
  LimbR (seeReset s) pa a0 a1 a2 a3 ∧ LimbR (seeReset s) pb b0 b1 b2 b3 ∧
  pa.toNat + 40 ≤ 2 ^ 55 ∧ pb.toNat + 40 ≤ 2 ^ 55 ∧
  FetchBacked base (seeReset s) ∧ base.toNat + 140 ≤ 2 ^ 55

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
