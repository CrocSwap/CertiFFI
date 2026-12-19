/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Std.Cycle CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- **CT0, indexed, with a carried pair relation.** -/
def CT0ClaimVR (real : Type) [SailReal real] (inv : InventoryWitnesses) (er : Event → Event)
    (L : Nat → SLab) (R : State → State → Prop) (N : Nat) : Prop :=
  ∀ (s s' t : State), SLow (L 0) s s' → R s s' → RunG (UserCycle real inv) N s t →
    ∃ t', RunG (UserCycle real inv) N s' t' ∧ SameObs er s t s' t' ∧ SLow (L N) t t' ∧ R t t'

/-- Lockstep on `SLow ∧ R` pairs. -/
def LockstepVR (real : Type) [SailReal real] (inv : InventoryWitnesses) (L : Nat → SLab)
    (R : State → State → Prop) (N : Nat) : Prop :=
  ∀ i, i < N → ∀ s s' t, SLow (L i) s s' → R s s' → UserCycle real inv s t →
    ∃ t', UserCycle real inv s' t'

end CertiFFI.Card.Rules.Release.TwoRun
