/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Std.Cycle CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- **CT0's statement**: related states give `n`-step user runs with equal observations and
related ends. -/
def CT0Claim (real : Type) [SailReal real] (inv : InventoryWitnesses) (er : Event → Event)
    (S : SLab) : Prop :=
  ∀ (n : Nat) (s s' t : State), SLow S s s' → RunG (UserCycle real inv) n s t →
    ∃ t', RunG (UserCycle real inv) n s' t' ∧ SameObs er s t s' t' ∧ SLow S t t'

/-- B4-LOCK, the lockstep obligation (reviewer-2 MED-1): from related states, if the first run
takes a user step then so does the second. -/
def Lockstep (real : Type) [SailReal real] (inv : InventoryWitnesses) (S : SLab) : Prop :=
  ∀ s s' t, SLow S s s' → UserCycle real inv s t → ∃ t', UserCycle real inv s' t'

end CertiFFI.Card.Rules.Release.TwoRun
