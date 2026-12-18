/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Interface.CT.V1
public import IsaWitness.ModelIface.Step.Export.CT.Event

public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Entry
open CertiFFI.Card.Rules.Release.CT.Layout
open CertiFFI.Card.Rules.Release.CT.Normal
open CertiFFI.Card.Rules.Release.CT.Tick
open CertiFFI.Card.Rules.Release.CT.V1
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.CT
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {real : Type} [SailReal real] {l : Layout} {s t u v : State}
variable {i : Nat} {xs ys : List Tick}

theorem Normal.unique {a b : Tick} (h : Normal real l i s t a) (k : Normal real l i s u b) :
    t = u ∧ a = b := by
  cases h.cycle.symm.trans k.cycle
  obtain ⟨es, he, _, rfl⟩ := h.events
  obtain ⟨fs, hf, _, rfl⟩ := k.events
  cases List.append_cancel_left (he.1.symm.trans hf.1)
  exact ⟨rfl, rfl⟩

theorem Run.endpoint (h : Run real l t i s xs) :
    i + xs.length = l.loads + 1 ∧ t.regs._PC = (target l) := by
  induction xs generalizing i s with
  | nil => rw [Run] at h; cases h.2.1; exact ⟨h.1, h.2.2⟩
  | cons a xs ih =>
    rw [Run] at h
    obtain ⟨u, _, rest⟩ := h
    obtain ⟨count, last⟩ := ih rest
    exact ⟨by rw [List.length_cons]; omega, last⟩

theorem Run.unique (h : Run real l t i s xs) (k : Run real l u i s ys) :
    t = u ∧ xs = ys := by
  have size := h.endpoint.1.trans k.endpoint.1.symm
  induction xs generalizing i s ys with
  | nil =>
    cases ys with
    | nil =>
      rw [Run] at h k
      exact ⟨h.2.1.symm.trans k.2.1, rfl⟩
    | cons => simp at size
  | cons a xs ih =>
    cases ys with
    | nil => simp at size
    | cons b ys =>
      rw [Run] at h k
      obtain ⟨m, hm, r⟩ := h
      obtain ⟨n, hn, q⟩ := k
      obtain ⟨rfl, rfl⟩ := hm.unique hn
      obtain ⟨rfl, rfl⟩ := ih r q (r.endpoint.1.trans q.endpoint.1.symm)
      exact ⟨rfl, rfl⟩

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Flattening the records covers exactly the original append, including RET.
The split into individual cycles remains available in the input witness. -/
theorem Run.coverage (h : Run real l t i s xs) :
    ∃ es, Cut s t es ∧ es.map slot = xs.flatMap Tick.slots := by
  induction xs generalizing i s with
  | nil =>
    rw [Run] at h
    cases h.2.1
    exact ⟨[], ⟨(List.append_nil _).symm, by simp [Covered]⟩, rfl⟩
  | cons a xs ih =>
    rw [Run] at h
    obtain ⟨m, head, rest⟩ := h
    obtain ⟨es, he, _, rfl⟩ := head.events
    obtain ⟨fs, hf, slots⟩ := ih rest
    exact ⟨es ++ fs, he.trans hf, by rw [List.map_append, slots, List.flatMap_cons]⟩

theorem Run.observed (h : Run real l t i s xs) :
    (Leak.cycleLeak s t).2.map some = xs.flatMap Tick.slots := by
  obtain ⟨es, he, hs⟩ := h.coverage
  rw [Leak.cycleLeak, he.delta]
  exact he.2.erase.symm.trans hs

theorem Run.agree (h : Run real l t i s xs) (k : Run real l v i u xs) :
    (Leak.cycleLeak s t).2 = (Leak.cycleLeak u v).2 := by
  have eq := h.observed.trans k.observed.symm
  simpa only [List.filterMap_map, Function.comp_def, id_eq, List.filterMap_some] using
    congrArg (List.filterMap id) eq

/-- All witnessed executions have the same records and physical observer, including
any other witnesses than those produced by the paired proof. -/
theorem V1.allRuns {inv : InventoryWitnesses} {profile : State → Prop}
    (cert : V1 real inv l profile) (hs : Admitted l profile s) (ht : Admitted l profile t)
    (pair : Related l s t) (a : Run real l u 0 s xs) (b : Run real l v 0 t ys) :
    xs = ys ∧ xs.length = l.loads + 1 ∧ u.regs._PC = (target l) ∧ v.regs._PC = (target l) ∧
    Leak.cycleLeak s u = Leak.cycleLeak t v ∧ Final l u v := by
  obtain ⟨zs, m, n, left, right, final⟩ := cert.paired s t hs ht pair
  obtain ⟨rfl, rfl⟩ := a.unique left
  obtain ⟨rfl, rfl⟩ := b.unique right
  refine ⟨rfl, by simpa using a.endpoint.1, a.endpoint.2, b.endpoint.2, ?_, final⟩
  exact Prod.ext (hs.1.start.trans ht.1.start.symm) (a.agree b)

end CertiFFI.Card.Rules.Release.CT
