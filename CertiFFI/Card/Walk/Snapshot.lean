/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep

/-! Lift pure snapshot invariants to region predicates. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open Region OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

def holds (s₀ : State) (P : StateSnap → Prop) (s : State) : Prop :=
  ∃ t, P t ∧ atSnap s₀ t s

variable {E : Env} {s₀ : State} {pc next : BitVec 64} {P Q : StateSnap → Prop}

theorem establish {t : StateSnap} {A : State → Prop}
    (edge : Contract E pc next A (atSnap s₀ t)) (post : Q t) :
    Contract E pc next A (holds s₀ Q) :=
  Contract.conseq (fun _ h => h) edge (fun _ h => ⟨t, post, h⟩)

/-- An edge may choose its load data and hence its output from the input invariant. -/
theorem fromHolds {B : State → Prop}
    (step : ∀ t, P t → Contract E pc next (atSnap s₀ t) B) :
    Contract E pc next (holds s₀ P) B := by
  rintro s atPC ⟨t, ht, hs⟩
  exact step t ht s atPC hs

end CertiFFI.Card.Walk.OpStep
end
