/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.Export.InstructionFacts.TwoRun
public import CertiFFI.Grades.Interface.Relation
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree

/-!
# `Release.TwoRun.Bridge`: two-run facts as the Grades contract (D1634)

A `PairAt` fact from every pair of low-equivalent states is the Grades single-step contract
`TwoRunStepP` for the step relation "the computation succeeds": the observation (`gradeCycleObs`:
input PC and the write-erased event delta) is equal, and the output label gives the output policy.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
set_option autoImplicit false

theorem gradeEventDelta_of_append {s t : State} {es : List Event}
    (h : t.events.toList = s.events.toList ++ es) : gradeEventDelta s t = es := by
  have len : s.events.toList.length = s.events.size := Array.length_toList
  simp only [gradeEventDelta, Array.toList_extract]
  rw [show t.events.size = t.events.toList.length from Array.length_toList.symm, h,
    List.extract, ← len, List.drop_left, List.length_append, Nat.add_sub_cancel_left,
    List.take_length]

/-- A two-run fact for a computation is the Grades contract for its successful runs. -/
theorem twoRunStepP_of_pair [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {P : State → Prop} {m : SailM Unit} {L Le L' : Lab}
    (hinv : ∀ r, L'.inv r → L.inv r) (hpc : Loc.field ._PC ∈ L'.pub)
    (h : ∀ s s', P s → P s' → Low L s s' →
      PairAt gradeEraseValue Le L' (fun _ _ => True) m m s s') :
    TwoRunStepP (fun s t => P s ∧ m s = .ok () t) (SecPolicy.ofLocs L.pub L.pubMem)
      (SecPolicy.ofLocs L'.pub L'.pubMem) (fun s => L.inv s.regs) := by
  intro s₁ s₂ t₁ t₂ i₁ i₂ hlow r₁ r₂
  obtain ⟨hpc₀, ⟨ag, ch, oc⟩, mem⟩ := hlow
  obtain ⟨p₁, e₁⟩ := r₁
  obtain ⟨p₂, e₂⟩ := r₂
  have hp := h s₁ s₂ p₁ p₂ ⟨ag, ch, oc, mem, i₁, i₂⟩
  unfold PairAt at hp
  rw [e₁, e₂] at hp
  obtain ⟨_, ⟨es, es', a₁, a₂, he⟩, hl⟩ := hp
  refine ⟨?_, ⟨?_, ⟨hl.regs, hl.choice, hl.occ⟩, hl.mem⟩, hinv _ hl.inv, hinv _ hl.inv'⟩
  · simp only [gradeCycleObs, hpc₀, gradeEventDelta_of_append a₁, gradeEventDelta_of_append a₂,
      he]
  · exact IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_PC hl.regs hpc

/-- From related runs, one computation succeeds exactly when the other does. -/
theorem ok_iff_of_pairAt {er : Event → Event} {Le L' : Lab} {V : Unit → Unit → Prop}
    {m : SailM Unit} {s s' : State} (h : PairAt er Le L' V m m s s') :
    (∃ t, m s = .ok () t) ↔ (∃ t', m s' = .ok () t') := by
  unfold PairAt at h
  constructor
  · rintro ⟨t, e⟩
    rw [e] at h
    revert h
    cases m s' with
    | ok b t' => intro _; exact ⟨t', rfl⟩
    | error e t' => intro h; exact h.elim
  · rintro ⟨t', e⟩
    rw [e] at h
    revert h
    cases m s with
    | ok b t => intro _; exact ⟨t, rfl⟩
    | error e t => intro h; exact h.elim

/-- A two-run fact for a computation, with a public precondition, is the full Grades contract
(`TwoRunStepFullP`): the single-step contract and progress equivalence (both runs step or
neither). -/
theorem twoRunStepFullP_of_pair [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {P : State → Prop} {m : SailM Unit} {L Le L' : Lab}
    (hinv : ∀ r, L'.inv r → L.inv r) (hpc : Loc.field ._PC ∈ L'.pub)
    (hP : ReadyPub L.pub P)
    (h : ∀ s s', P s → P s' → Low L s s' →
      PairAt gradeEraseValue Le L' (fun _ _ => True) m m s s') :
    TwoRunStepFullP (fun s t => P s ∧ m s = .ok () t) L.pub L.pubMem L'.pub L'.pubMem
      (fun s => L.inv s.regs) := by
  refine ⟨twoRunStepP_of_pair hinv hpc h, ?_⟩
  intro s₁ s₂ i₁ i₂ hlow
  obtain ⟨_, ⟨ag, ch, oc⟩, mem⟩ := hlow
  have hs : Low L s₁ s₂ := ⟨ag, ch, oc, mem, i₁, i₂⟩
  have hp := hP s₁ s₂ ag
  constructor
  · rintro ⟨t, p₁, e⟩
    obtain ⟨t', e'⟩ := (ok_iff_of_pairAt (h s₁ s₂ p₁ (hp.1 p₁) hs)).1 ⟨t, e⟩
    exact ⟨t', hp.1 p₁, e'⟩
  · rintro ⟨t', p₂, e'⟩
    obtain ⟨t, e⟩ := (ok_iff_of_pairAt (h s₁ s₂ (hp.2 p₂) p₂ hs)).2 ⟨t', e'⟩
    exact ⟨t, hp.2 p₂, e⟩

end CertiFFI.Card.Rules.Release.TwoRun
