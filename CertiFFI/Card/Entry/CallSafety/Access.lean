/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ByteBudget

/-! Permission and mapping witnesses at a reached state. A mapping can
change physical pages at any byte. The byte view for a load comes from
the current snapshot, independently of the permission witnesses. -/
open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Access
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitMem
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

structure Normal (s : State) (b : BitVec 64) (n : Nat) : Prop where
  low : b.toNat + n ≤ 2 ^ 55
  normal : ∀ j < n, NormalLeaf (seeReset s) (b + BitVec.ofNat 64 j)

structure ReadGrant (s : State) (b : BitVec 64) (n : Nat) : Prop extends Normal s b n where
  present : ∀ j < n, (el0ReadByte? (seeReset s) (b + BitVec.ofNat 64 j)).isSome

structure WriteGrant (E : Env) (s : State) (b : BitVec 64) (n : Nat) : Prop
    extends Normal s b n where
  byte : ∀ j < n, StoreAccess s (b + BitVec.ofNat 64 j) 1
  inW : ∀ q, InFoot b n q → TagClosed E.writes q

def ReadMap (s : State) (b : BitVec 64) (n : Nat) (pa : Nat → Nat) : Prop :=
  ∀ j < n, el0ReadPA? (seeReset s) (b + BitVec.ofNat 64 j) = some (pa j)

def WriteMap (s : State) (b : BitVec 64) (n : Nat) (pa : Nat → Nat) : Prop :=
  ∀ j < n, ∃ u, el0Write? (seeReset s) (b + BitVec.ofNat 64 j) = some (pa j,u)

end CertiFFI.Card.Entry.CallSafety.Access
end
