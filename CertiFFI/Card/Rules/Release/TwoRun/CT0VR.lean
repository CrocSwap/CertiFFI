/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VRDefs
public import CertiFFI.Card.Rules.Release.TwoRun.StepPairRDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CT0V

/-!
# `Release.TwoRun.CT0VR`: CT0 with a carried pair relation (HIGH-B option B)

review-ct/burn-3 HIGH-B: a premise "every `SLow` pair satisfies a stronger relation" (e.g.
`UserContentRegsEq` or `WalkRegsEq`) is false for labels whose public set excludes the ambient
registers (PMU counters, SPE sample state, `EDSCR`). Option B carries such a relation `R` as a
PAIR invariant instead: it holds at the start pair and each step keeps it.

* `StepPairR er step S S' R`: from an `SLow S` pair in `R`, two steps give equal observations, an
  `SLow S'` pair, and `R` again.
* `CT0ClaimVR real inv er L R N`: `CT0ClaimV` with `R` on the start pair and at the end.
* `ct0VR_of_stepPairs`: from per-index lockstep (on `SLow ∧ R` pairs) and per-index `StepPairR`.
* `PairKeeps R m`: a monad action keeps `R` on two successful runs; the per-component obligations
  of a cycle (`stepPairR_of`: a `StepPair` plus `R` kept by the step gives a `StepPairR`).
Statements and the generic join only; the per-component `PairKeeps` proofs for the cycle are
option B's remaining work. Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun (StepKeeps StepPairR)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle
set_option autoImplicit false

/-- `StepPair` plus `R` kept gives `StepPairR`. -/
theorem stepPairR_of {er : Event → Event} {step : State → State → Prop} {S S' : SLab}
    {R : State → State → Prop} (h : StepPair er step S S') (hk : StepKeeps step S R) :
    StepPairR er step S S' R := by
  intro s s' t t' hs hr ht ht'
  obtain ⟨ho, hl⟩ := h s s' t t' hs ht ht'
  exact ⟨ho, hl, hk s s' t t' hs hr ht ht'⟩

theorem ct0VR_from {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {L : Nat → SLab} {R : State → State → Prop} {N : Nat}
    (hlock : LockstepVR real inv L R N)
    (hst : ∀ i, i < N → StepPairR er (UserCycle real inv) (L i) (L (i + 1)) R) :
    ∀ (m k : Nat) (s s' t : State), k + m ≤ N → SLow (L k) s s' → R s s' →
      RunG (UserCycle real inv) m s t →
      ∃ t', RunG (UserCycle real inv) m s' t' ∧ SameObs er s t s' t' ∧
        SLow (L (k + m)) t t' ∧ R t t' := by
  intro m k s s' t hk hs hr hrun
  induction hrun generalizing k s' with
  | zero s => exact ⟨s', RunG.zero s', SameObs.nil rfl rfl, by simpa using hs, hr⟩
  | @succ n _ u _ hstep _ ih =>
    obtain ⟨u', hu'⟩ := hlock k (by omega) _ _ _ hs hr hstep
    obtain ⟨ho, hl, hR⟩ := hst k (by omega) _ _ _ _ hs hr hstep hu'
    obtain ⟨t', hr', ho', hl', hR'⟩ := ih (k + 1) u' (by omega) hl hR
    refine ⟨t', RunG.succ hu' hr', ho.trans ho', ?_, hR'⟩
    have e : k + 1 + n = k + (n + 1) := by omega
    rw [← e]; exact hl'

/-- CT0 with a carried pair relation, from per-index lockstep and `StepPairR`s. -/
theorem ct0VR_of_stepPairs {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {L : Nat → SLab} {R : State → State → Prop} {N : Nat}
    (hlock : LockstepVR real inv L R N)
    (hst : ∀ i, i < N → StepPairR er (UserCycle real inv) (L i) (L (i + 1)) R) :
    CT0ClaimVR real inv er L R N := by
  intro s s' t hs hr hrun
  simpa using ct0VR_from hlock hst N 0 s s' t (by omega) hs hr hrun

end CertiFFI.Card.Rules.Release.TwoRun
