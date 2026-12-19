/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Observation
public import IsaWitness.Base.Tools.Export.InstructionFacts.STwoRun
public import CertiFFI.Card.Rules.Release.TwoRun.Bridge
public import IsaWitness.Forms.Interface.STwoRunE
public import CertiFFI.Grades.Interface.Relation
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Alg

/-!
# `Release.TwoRun.SBridge`: state-invariant two-run facts as the Grades contract (D1678)

Generalizes `Release.TwoRun.Bridge` from register-only `Lab` / `PairAt` to state-invariant
`SLab` / `SPairAt`, so `State → Prop` invariants (such as `TablesPublic`) are carried into
`Grades.TwoRunStepP` and `Grades.TwoRunStepFullP` as `fun s => S.lab.inv s.regs ∧ S.sinv s`,
or lifted to any ClaimCard state invariant `cardInv` implying `S.lab.inv s.regs ∧ S.sinv s`
(`twoRunStepFullP_of_spair_cardInv`, Reviewer-2 MED-1).
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
set_option autoImplicit false

/-- Any register-only `ReadyPub` precondition is also `SReadyPub`. -/
theorem sReadyPub_of_readyPub {S : SLab} {P : State → Prop} (h : ReadyPub S.lab.pub P) :
    SReadyPub S P :=
  fun s s' hs => h s s' hs.1.regs

/-- Reflexivity of `SLow` on any state satisfying `S.lab.inv s.regs` and `S.sinv s`. -/
theorem slow_refl [A : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {S : SLab} {s : State} (hi : S.lab.inv s.regs) (hs : S.sinv s) :
    SLow S s s :=
  ⟨⟨fun l _ => A.agree_of_frames (fp := []) (g := id) (fun _ => rfl) (fun _ h => nomatch h)
      s.regs l (List.mem_singleton_self l), rfl, rfl, fun _ _ => rfl, hi, hi⟩, hs, hs⟩

/-- Non-vacuity witness builder (Reviewer-2 MED-1): any state satisfying both `S.lab.inv`
(register-level invariant) and `S.sinv` (state-level invariant) witnesses `∃ s s', SLow S s s'`. -/
theorem slow_nonvacuous [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {S : SLab} (h : ∃ s : State, S.lab.inv s.regs ∧ S.sinv s) :
    ∃ s s' : State, SLow S s s' :=
  let ⟨s, hi, hs⟩ := h
  ⟨s, s, slow_refl hi hs⟩

/-- A state-invariant two-run fact for a computation is the Grades contract for its successful
runs, carrying `S.lab.inv s.regs ∧ S.sinv s` as the state invariant. -/
theorem twoRunStepP_of_spair [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {P : State → Prop} {m : SailM Unit} {S Se S' : SLab}
    (hinv : ∀ r, S'.lab.inv r → S.lab.inv r)
    (hsinv : ∀ s, S'.sinv s → S.sinv s)
    (hpc : Loc.field ._PC ∈ S'.lab.pub)
    (h : ∀ s s', P s → P s' → SLow S s s' →
      SPairAt gradeEraseValue Se S' (fun _ _ => True) m m s s') :
    TwoRunStepP (fun s t => P s ∧ m s = .ok () t)
      (SecPolicy.ofLocs S.lab.pub S.lab.pubMem)
      (SecPolicy.ofLocs S'.lab.pub S'.lab.pubMem)
      (fun s => S.lab.inv s.regs ∧ S.sinv s) := by
  intro s₁ s₂ t₁ t₂ i₁ i₂ hlow r₁ r₂
  obtain ⟨hpc₀, ⟨ag, ch, oc⟩, mem⟩ := hlow
  obtain ⟨p₁, e₁⟩ := r₁
  obtain ⟨p₂, e₂⟩ := r₂
  have hp := h s₁ s₂ p₁ p₂ ⟨⟨ag, ch, oc, mem, i₁.1, i₂.1⟩, i₁.2, i₂.2⟩
  unfold SPairAt at hp
  rw [e₁, e₂] at hp
  obtain ⟨_, ⟨es, es', a₁, a₂, he⟩, ⟨hl, hs₁, hs₂⟩⟩ := hp
  refine ⟨?_, ⟨?_, ⟨hl.regs, hl.choice, hl.occ⟩, hl.mem⟩,
    ⟨hinv _ hl.inv, hsinv _ hs₁⟩, ⟨hinv _ hl.inv', hsinv _ hs₂⟩⟩
  · simp only [gradeCycleObs, hpc₀, gradeEventDelta_of_append a₁, gradeEventDelta_of_append a₂,
      he]
  · exact IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_PC hl.regs hpc

/-- From state-invariant related runs, one computation succeeds exactly when the other does. -/
theorem ok_iff_of_spairAt {er : Event → Event} {Se S' : SLab} {V : Unit → Unit → Prop}
    {m : SailM Unit} {s s' : State} (h : SPairAt er Se S' V m m s s') :
    (∃ t, m s = .ok () t) ↔ (∃ t', m s' = .ok () t') := by
  unfold SPairAt at h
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

/-- A state-invariant two-run fact, with a public precondition, is the full Grades contract
(`TwoRunStepFullP`): the single-step contract and progress equivalence, carrying
`S.lab.inv s.regs ∧ S.sinv s` as the state invariant. -/
theorem twoRunStepFullP_of_spair [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {P : State → Prop} {m : SailM Unit} {S Se S' : SLab}
    (hinv : ∀ r, S'.lab.inv r → S.lab.inv r)
    (hsinv : ∀ s, S'.sinv s → S.sinv s)
    (hpc : Loc.field ._PC ∈ S'.lab.pub)
    (hP : SReadyPub S P)
    (h : ∀ s s', P s → P s' → SLow S s s' →
      SPairAt gradeEraseValue Se S' (fun _ _ => True) m m s s') :
    TwoRunStepFullP (fun s t => P s ∧ m s = .ok () t)
      S.lab.pub S.lab.pubMem S'.lab.pub S'.lab.pubMem
      (fun s => S.lab.inv s.regs ∧ S.sinv s) := by
  refine ⟨twoRunStepP_of_spair hinv hsinv hpc h, ?_⟩
  intro s₁ s₂ i₁ i₂ hlow
  obtain ⟨_, ⟨ag, ch, oc⟩, mem⟩ := hlow
  have hs : SLow S s₁ s₂ := ⟨⟨ag, ch, oc, mem, i₁.1, i₂.1⟩, i₁.2, i₂.2⟩
  have hp := hP s₁ s₂ hs
  constructor
  · rintro ⟨t, p₁, e⟩
    obtain ⟨t', e'⟩ := (ok_iff_of_spairAt (h s₁ s₂ p₁ (hp.1 p₁) hs)).1 ⟨t, e⟩
    exact ⟨t', hp.1 p₁, e'⟩
  · rintro ⟨t', p₂, e'⟩
    obtain ⟨t, e⟩ := (ok_iff_of_spairAt (h s₁ s₂ (hp.2 p₂) p₂ hs)).2 ⟨t', e'⟩
    exact ⟨t, hp.2 p₂, e⟩

/-- Lift a state-invariant two-run fact to any ClaimCard state invariant `cardInv` that implies
`S.lab.inv s.regs ∧ S.sinv s` and is preserved by the step (Reviewer-2 MED-1). -/
theorem twoRunStepFullP_of_spair_cardInv [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {P cardInv : State → Prop} {m : SailM Unit} {S Se S' : SLab}
    (hcard : ∀ s, cardInv s → S.lab.inv s.regs ∧ S.sinv s)
    (hcard_step : ∀ s t, cardInv s → P s → m s = .ok () t → cardInv t)
    (hpc : Loc.field ._PC ∈ S'.lab.pub)
    (hP : SReadyPub S P)
    (h : ∀ s s', P s → P s' → SLow S s s' →
      SPairAt gradeEraseValue Se S' (fun _ _ => True) m m s s') :
    TwoRunStepFullP (fun s t => P s ∧ m s = .ok () t)
      S.lab.pub S.lab.pubMem S'.lab.pub S'.lab.pubMem cardInv := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ t₁ t₂ i₁ i₂ hlow r₁ r₂
    obtain ⟨hpc₀, ⟨ag, ch, oc⟩, mem⟩ := hlow
    obtain ⟨p₁, e₁⟩ := r₁
    obtain ⟨p₂, e₂⟩ := r₂
    have c₁ := hcard s₁ i₁
    have c₂ := hcard s₂ i₂
    have hp := h s₁ s₂ p₁ p₂ ⟨⟨ag, ch, oc, mem, c₁.1, c₂.1⟩, c₁.2, c₂.2⟩
    unfold SPairAt at hp
    rw [e₁, e₂] at hp
    obtain ⟨_, ⟨es, es', a₁, a₂, he⟩, ⟨hl, _, _⟩⟩ := hp
    refine ⟨?_, ⟨?_, ⟨hl.regs, hl.choice, hl.occ⟩, hl.mem⟩,
      hcard_step s₁ t₁ i₁ p₁ e₁, hcard_step s₂ t₂ i₂ p₂ e₂⟩
    · simp only [gradeCycleObs, hpc₀, gradeEventDelta_of_append a₁,
        gradeEventDelta_of_append a₂, he]
    · exact IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_PC hl.regs hpc
  · intro s₁ s₂ i₁ i₂ hlow
    obtain ⟨_, ⟨ag, ch, oc⟩, mem⟩ := hlow
    have c₁ := hcard s₁ i₁
    have c₂ := hcard s₂ i₂
    have hs : SLow S s₁ s₂ := ⟨⟨ag, ch, oc, mem, c₁.1, c₂.1⟩, c₁.2, c₂.2⟩
    have hp := hP s₁ s₂ hs
    constructor
    · rintro ⟨t, p₁, e⟩
      obtain ⟨t', e'⟩ := (ok_iff_of_spairAt (h s₁ s₂ p₁ (hp.1 p₁) hs)).1 ⟨t, e⟩
      exact ⟨t', hp.1 p₁, e'⟩
    · rintro ⟨t', p₂, e'⟩
      obtain ⟨t, e⟩ := (ok_iff_of_spairAt (h s₁ s₂ (hp.2 p₂) p₂ hs)).2 ⟨t', e'⟩
      exact ⟨t, hp.2 p₂, e⟩

/-- From error-parameterized state-invariant related runs, one succeeds iff the other does. -/
theorem ok_iff_of_spairAtE {er : Event → Event} {E : State → State → Prop} {S' : SLab}
    {V : Unit → Unit → Prop} {m : SailM Unit} {s s' : State}
    (h : IsaWitness.Forms.TwoRun.SPairAtE er E S' V m m s s') :
    (∃ t, m s = .ok () t) ↔ (∃ t', m s' = .ok () t') := by
  unfold IsaWitness.Forms.TwoRun.SPairAtE at h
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

/-- Lift an error-parameterized state-invariant two-run fact (`SPairAtE`) to `TwoRunStepFullP`
for any ClaimCard state invariant `cardInv` implying `S.lab.inv s.regs ∧ S.sinv s`. -/
theorem twoRunStepFullP_of_spairE_cardInv [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {P cardInv : State → Prop} {m : SailM Unit} {S S' : SLab} {E : State → State → Prop}
    (hcard : ∀ s, cardInv s → S.lab.inv s.regs ∧ S.sinv s)
    (hcard_step : ∀ s t, cardInv s → P s → m s = .ok () t → cardInv t)
    (hpc : Loc.field ._PC ∈ S'.lab.pub)
    (hP : SReadyPub S P)
    (h : ∀ s s', P s → P s' → SLow S s s' →
      IsaWitness.Forms.TwoRun.SPairAtE gradeEraseValue E S' (fun _ _ => True) m m s s') :
    TwoRunStepFullP (fun s t => P s ∧ m s = .ok () t)
      S.lab.pub S.lab.pubMem S'.lab.pub S'.lab.pubMem cardInv := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ t₁ t₂ i₁ i₂ hlow r₁ r₂
    obtain ⟨hpc₀, ⟨ag, ch, oc⟩, mem⟩ := hlow
    obtain ⟨p₁, e₁⟩ := r₁
    obtain ⟨p₂, e₂⟩ := r₂
    have c₁ := hcard s₁ i₁
    have c₂ := hcard s₂ i₂
    have hp := h s₁ s₂ p₁ p₂ ⟨⟨ag, ch, oc, mem, c₁.1, c₂.1⟩, c₁.2, c₂.2⟩
    unfold IsaWitness.Forms.TwoRun.SPairAtE at hp
    rw [e₁, e₂] at hp
    obtain ⟨_, ⟨es, es', a₁, a₂, he⟩, ⟨hl, _, _⟩⟩ := hp
    refine ⟨?_, ⟨?_, ⟨hl.regs, hl.choice, hl.occ⟩, hl.mem⟩,
      hcard_step s₁ t₁ i₁ p₁ e₁, hcard_step s₂ t₂ i₂ p₂ e₂⟩
    · simp only [gradeCycleObs, hpc₀, gradeEventDelta_of_append a₁,
        gradeEventDelta_of_append a₂, he]
    · exact IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts.agree_PC hl.regs hpc
  · intro s₁ s₂ i₁ i₂ hlow
    obtain ⟨_, ⟨ag, ch, oc⟩, mem⟩ := hlow
    have c₁ := hcard s₁ i₁
    have c₂ := hcard s₂ i₂
    have hs : SLow S s₁ s₂ := ⟨⟨ag, ch, oc, mem, c₁.1, c₂.1⟩, c₁.2, c₂.2⟩
    have hp := hP s₁ s₂ hs
    constructor
    · rintro ⟨t, p₁, e⟩
      obtain ⟨t', e'⟩ := (ok_iff_of_spairAtE (h s₁ s₂ p₁ (hp.1 p₁) hs)).1 ⟨t, e⟩
      exact ⟨t', hp.1 p₁, e'⟩
    · rintro ⟨t', p₂, e'⟩
      obtain ⟨t, e⟩ := (ok_iff_of_spairAtE (h s₁ s₂ (hp.2 p₂) p₂ hs)).2 ⟨t', e'⟩
      exact ⟨t, hp.2 p₂, e⟩

end CertiFFI.Card.Rules.Release.TwoRun
