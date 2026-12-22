/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedContract

/-! A block can retain a more recent walk origin while its access proofs use the original state. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.RecordedContract
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {P : BitVec 64 → Prop}
  {pc next : BitVec 64} {s₀ parent : State} {v w : StateSnap}

theorem recent (front : Walks (seeReset s₀) (seeReset parent))
    (edge : RecordedContract plan E P pc next (atSnap s₀ v) (atSnap s₀ w)) :
    RecordedContract plan E P pc next (atSnap parent v) (atSnap parent w) := by
  intro s start h
  obtain ⟨n,t,run,exit,post,log⟩ := edge s start ⟨front.trans h.1,h.2⟩
  exact ⟨n,t,run,exit,⟨h.1.trans run.walk,post.2⟩,log⟩

theorem recentPost {A : StateSnap → Prop} (front : Walks (seeReset s₀) (seeReset parent))
    (edge : RecordedContract plan E P pc next (atSnap s₀ v) (holds s₀ A)) :
    RecordedContract plan E P pc next (atSnap parent v) (holds parent A) := by
  intro s start h
  obtain ⟨n,t,run,exit,⟨w,a,post⟩,log⟩ := edge s start ⟨front.trans h.1,h.2⟩
  exact ⟨n,t,run,exit,⟨w,a,h.1.trans run.walk,post.2⟩,log⟩

end CertiFFI.Card.Entry.RecordedContract
end
