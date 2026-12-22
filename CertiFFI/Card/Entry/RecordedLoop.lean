/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLift

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Recorded
open CertiFFI.Card.Walk.Region
open OSWitness.Machine IsaWitness.Std
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {a : State}

/-- The invariant carries the loop head or exit PC and the functional state.
The stride includes any child calls and the branch at the end of the body. -/
theorem loop {count stride : Nat} {inv : Nat → State → Prop}
    (init : inv 0 a)
    (step : ∀ i < count, ∀ s, inv i s →
      ∃ t, Run E stride s t ∧ Recorded plan E P stride s t ∧ inv (i+1) t) :
    ∃ t, Run E (count*stride) a t ∧ Recorded plan E P (count*stride) a t ∧ inv count t := by
  induction count with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨a,Run.refl E a,⟨SysRun.refl E a,fun _ k =>
      ⟨[],[k],[],.nil _ _,rfl,fun _ h => by cases h⟩⟩,init⟩
  | succ i ih =>
    obtain ⟨s,front,prior,atHead⟩ := ih (fun j lt => step j (by omega))
    obtain ⟨t,last,row,done⟩ := step i (by omega) s atHead
    rw [Nat.succ_mul]
    exact ⟨t,front.append last,prior.append row,done⟩

/-- An iteration and local cycle name a counted prefix even when PCs repeat.
Use this bound with lookupWithWalk on the same combined record. -/
theorem loopIndex {count stride i j : Nat} (iter : i < count) (offset : j < stride) :
    i*stride+j < count*stride := by
  have h := Nat.mul_le_mul_right stride iter
  rw [Nat.succ_mul] at h
  omega

end CertiFFI.Card.Entry.Recorded
end
