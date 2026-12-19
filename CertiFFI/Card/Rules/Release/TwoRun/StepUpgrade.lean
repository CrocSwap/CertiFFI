/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RunPair

/-!
# `Release.TwoRun.StepUpgrade`: strengthening a step pairing's end scope by single-run facts

A cycle's pairing is proved at labels whose state invariant must hold at every intermediate state
of the cycle (e.g. after decode, before the PC advances), so it cannot carry per-index facts such
as "the PC is at word `k + 1`". `StepPair.upgrade`: if each run's step, from a state in `S.sinv`,
ends in `B`, a pairing to `S'` gives a pairing to `S'` with `sinv := B` (same `Lab`).
`SLow.upgrade` is the pointwise form. Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- `SLow` at a label, with both states in `B`, is `SLow` at the same label with `sinv := B`. -/
theorem SLow.upgrade {S : SLab} {B : State → Prop} {t t' : State} (h : SLow S t t') (hb : B t)
    (hb' : B t') : SLow ⟨S.lab, B⟩ t t' :=
  ⟨h.1, hb, hb'⟩

/-- A step pairing's end scope, strengthened by a single-run postcondition of the step. -/
theorem StepPair.upgrade {er : Event → Event} {step : State → State → Prop} {S S' : SLab}
    {B : State → Prop} (h : StepPair er step S S')
    (hpost : ∀ s t, S.sinv s → step s t → B t) : StepPair er step S ⟨S'.lab, B⟩ := by
  intro s s' t t' hs ht ht'
  obtain ⟨ho, hl⟩ := h s s' t t' hs ht ht'
  exact ⟨ho, SLow.upgrade hl (hpost s t hs.2.1 ht) (hpost s' t' hs.2.2 ht')⟩

/-- A step pairing from a weaker start scope: `A → S.sinv` on both states. -/
theorem StepPair.weaken {er : Event → Event} {step : State → State → Prop} {S S' : SLab}
    {A : State → Prop} (h : StepPair er step S S') (ha : ∀ s, A s → S.sinv s) :
    StepPair er step ⟨S.lab, A⟩ S' := by
  intro s s' t t' hs ht ht'
  exact h s s' t t' ⟨hs.1, ha s hs.2.1, ha s' hs.2.2⟩ ht ht'

end CertiFFI.Card.Rules.Release.TwoRun
