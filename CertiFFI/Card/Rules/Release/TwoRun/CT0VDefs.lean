/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Std.Cycle CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- **CT0, indexed**: related states at `L 0` give `N`-step user runs with equal observations,
ending related at `L N`. -/
def CT0ClaimV (real : Type) [SailReal real] (inv : InventoryWitnesses) (er : Event → Event)
    (L : Nat → SLab) (N : Nat) : Prop :=
  ∀ (s s' t : State), SLow (L 0) s s' → RunG (UserCycle real inv) N s t →
    ∃ t', RunG (UserCycle real inv) N s' t' ∧ SameObs er s t s' t' ∧ SLow (L N) t t'

/-- B4-LOCK per index: before step `i < N`, related states step together. -/
def LockstepV (real : Type) [SailReal real] (inv : InventoryWitnesses) (L : Nat → SLab)
    (N : Nat) : Prop :=
  ∀ i, i < N → ∀ s s' t, SLow (L i) s s' → UserCycle real inv s t →
    ∃ t', UserCycle real inv s' t'

end CertiFFI.Card.Rules.Release.TwoRun
