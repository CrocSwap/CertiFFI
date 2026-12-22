/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedContract

/-! A mapped data window may exclude tagged aliases. Project its record to
the enclosing scope without changing the access plan or the execution. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false

variable {E : Env} {plan : AccessPlan} {P Q : VA → Prop}

theorem Retired.widen {p : RunStep} {op : Listing.Op} {d : Nat}
    (h : Retired E P p op d) (sub : ∀ q, P q → Q q) : Retired E Q p op d := by
  refine ⟨h.code,h.cursor,h.plain,h.nr,?_⟩
  have a := h.access
  cases eq : shape op <;> rw [eq] at a <;> simp only at a ⊢
  exact ⟨a.stack,a.positive,⟨a.span.low,a.span.aligned,fun i hi => sub _ (a.span.covers i hi)⟩,
    a.permission⟩

theorem Recorded.widen {s t : State} {n : Nat}
    (h : Recorded plan E P n s t) (sub : ∀ q, P q → Q q) : Recorded plan E Q n s t := by
  refine ⟨h.run,?_⟩
  intro main k
  obtain ⟨xs,ks,os,path,len,each⟩ := h.visits main k
  refine ⟨xs,ks,os,path,len,?_⟩
  intro p mem
  obtain ⟨inside,walk,op,d,row,cert⟩ := each p mem
  exact ⟨inside,walk,op,d,row,cert.widen sub⟩

theorem RecordedContract.widen {a b : VA} {I R : State → Prop}
    (h : RecordedContract plan E P a b I R) (sub : ∀ q, P q → Q q) :
    RecordedContract plan E Q a b I R := by
  intro s atPC pre
  obtain ⟨n,t,run,exit,post,log⟩ := h s atPC pre
  exact ⟨n,t,run,exit,post,log.widen sub⟩

end CertiFFI.Card.Entry
end
