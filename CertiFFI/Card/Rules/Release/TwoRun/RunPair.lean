/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RunPairDefs
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubOK
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser

/-!
# `Release.TwoRun.RunPair`: joining per-step two-run pairings over a run (CT0 B2)

A step relation `step` (a card's `UserCycle real inv`) is paired from label `S` to label `S'`
(`StepPair er step S S'`) when any two steps from `SLow S` states have the same erased events and
end `SLow S'`. `runG_pair`: if step `i` is paired from `L i` to `L (i+1)` for every `i < n`, two
`n`-step runs (`Cycle.RunG`) from `SLow (L 0)` states have the same erased events and end
`SLow (L n)`. `runG_pair_from` is the same from any start index `k`, for a run that begins
partway. `stepPair_of_spairM` turns a functional pairing (`SPairM`, the form of the cycle lifts)
into a `StepPair` of its normal results. Generic in the step, labels and observer; not a CT0
claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle
set_option autoImplicit false

/-- A functional pairing gives a `StepPair` for the relation "returns normally". -/
theorem stepPair_of_spairM {er : Event → Event} {ε α : Type} {S Se S' : SLab}
    {V : α → α → Prop} {m : EStateM ε State α} (h : SPairM er S Se S' V m m) :
    StepPair er (fun s t => ∃ a, m s = .ok a t) S S' := by
  intro s s' t t' hs ht ht'
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := ht'
  have hp := h s s' hs
  unfold SPairAt at hp
  rw [ha, hb] at hp
  exact ⟨hp.2.1, hp.2.2⟩

/-- A `StepPair` survives weakening its end label. -/
theorem StepPair.mono {er : Event → Event} {step : State → State → Prop} {S S' S'' : SLab}
    (h : StepPair er step S S') (hle : S'.Le S'') : StepPair er step S S'' :=
  fun s s' t t' hs ht ht' => ⟨(h s s' t t' hs ht ht').1, hle _ _ (h s s' t t' hs ht ht').2⟩

/-- The join from start index `k`: `n` paired steps from `L k` to `L (k + n)`. -/
theorem runG_pair_from {er : Event → Event} {step : State → State → Prop} (L : Nat → SLab) :
    ∀ (n k : Nat), (∀ i, k ≤ i → i < k + n → StepPair er step (L i) (L (i + 1))) →
    ∀ {s s' t t' : State}, RunG step n s t → RunG step n s' t' → SLow (L k) s s' →
      SameObs er s t s' t' ∧ SLow (L (k + n)) t t'
  | 0, k, _, s, s', t, t', hr, hr', hs => by
    cases hr; cases hr'
    exact ⟨SameObs.nil rfl rfl, hs⟩
  | n + 1, k, hst, s, s', t, t', hr, hr', hs => by
    cases hr with
    | succ hsu hut =>
      cases hr' with
      | succ hsu' hut' =>
        obtain ⟨ho, hl⟩ := hst k (Nat.le_refl k) (by omega) _ _ _ _ hs hsu hsu'
        have ih := runG_pair_from L n (k + 1)
          (fun i h1 h2 => hst i (by omega) (by omega)) hut hut' hl
        rw [show k + 1 + n = k + (n + 1) by omega] at ih
        exact ⟨ho.trans ih.1, ih.2⟩

/-- The join: `n` steps, step `i` paired from `L i` to `L (i + 1)`. -/
theorem runG_pair {er : Event → Event} {step : State → State → Prop} (L : Nat → SLab) (n : Nat)
    (hst : ∀ i, i < n → StepPair er step (L i) (L (i + 1)))
    {s s' t t' : State} (hr : RunG step n s t) (hr' : RunG step n s' t')
    (hs : SLow (L 0) s s') : SameObs er s t s' t' ∧ SLow (L n) t t' := by
  have h := runG_pair_from L n 0 (fun i _ h2 => hst i (by omega)) hr hr' hs
  rwa [Nat.zero_add] at h

/-- The join at one label: a step paired from `S` to itself pairs every run. -/
theorem runG_pair_const {er : Event → Event} {step : State → State → Prop} {S : SLab}
    (h : StepPair er step S S) (n : Nat) {s s' t t' : State} (hr : RunG step n s t)
    (hr' : RunG step n s' t') (hs : SLow S s s') : SameObs er s t s' t' ∧ SLow S t t' :=
  runG_pair (fun _ => S) n (fun _ _ => h) hr hr' hs

end CertiFFI.Card.Rules.Release.TwoRun
