/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Line
/-!
# `Release.Export.LineCert.LoopRun`: run composition and counted loops over any step relation

The Ph2 loop rule's base layer (D2286/D2309): the ports of launch-1-runtime's
`NativeLoopView.append_success` / `counted`, Uget's `Chain.chain` and `ModelRunView`'s run
segments, restated over `RunG step` for any step relation (`SailCycle`, `UserCycle`, ...).
`runG_append` composes runs, `runG_split` cuts one at any index, `counted_exists` is the counted
loop (a fixed-length body taking `Inv i` to `Inv (i + 1)`; progress form) and `counted_all` its
universal companion (every run of `b * i` steps from `Inv 0` ends in `Inv i`). No model
hypotheses: the step relation is a parameter.
-/
@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.RunG
open IsaWitness.Std IsaWitness.Std.Cycle

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- **Runs compose** (`NativeLoopView.append_success`). -/
theorem runG_append {step : State → State → Prop} :
    ∀ {a b : Nat} {s u t : State}, RunG step a s u → RunG step b u t → RunG step (a + b) s t := by
  intro a b s u t r1 r2
  induction r1 with
  | zero => simpa using r2
  | @succ m s v u h _ ih =>
    rw [show m + 1 + b = (m + b) + 1 by omega]
    exact .succ h (ih r2)

/-- **A run splits at any index** (`ModelRunView.segment_of_run`). -/
theorem runG_split {step : State → State → Prop} :
    ∀ {a b : Nat} {s t : State}, RunG step (a + b) s t →
      ∃ u, RunG step a s u ∧ RunG step b u t := by
  intro a
  induction a with
  | zero => intro b s t r; exact ⟨s, .zero s, by simpa using r⟩
  | succ a ih =>
    intro b s t r
    rw [show a + 1 + b = (a + b) + 1 by omega] at r
    cases r with
    | succ h r' =>
      obtain ⟨u, r1, r2⟩ := ih r'
      exact ⟨u, .succ h r1, r2⟩

/-- **Every prefix of a run exists** (`ModelRunView.steps_successful`): a run of `n` steps has
a run of each length `m ≤ n` from the same start. -/
theorem runG_prefix {step : State → State → Prop} {n : Nat} {s t : State}
    (r : RunG step n s t) {m : Nat} (hm : m ≤ n) : ∃ u, RunG step m s u := by
  obtain ⟨u, r1, -⟩ := runG_split (a := m) (b := n - m) (by rw [Nat.add_sub_cancel' hm]; exact r)
  exact ⟨u, r1⟩

/-- **The counted loop, progress form** (`NativeLoopView.counted`, `Uget.Chain.chain` at
`b = 1`): a body of `b` steps that, from `Inv i` and `Q`, has a run and whose runs reach
`Inv (i + 1)` and `Q`, gives from `Inv 0` and `Q` a run of `b * i` steps to `Inv i` and `Q` for
every `i ≤ bound`. -/
theorem counted_exists (step : State → State → Prop) (b bound : Nat)
    (Inv : Nat → State → Prop) (Q : State → Prop)
    (hprog : ∀ i, i < bound → ∀ s, Inv i s → Q s → ∃ t, RunG step b s t)
    (hbody : ∀ i, i < bound → ∀ s t, Inv i s → Q s → RunG step b s t → Inv (i + 1) t ∧ Q t)
    (s : State) (h0 : Inv 0 s) (hq : Q s) :
    ∀ i, i ≤ bound → ∃ t, RunG step (b * i) s t ∧ Inv i t ∧ Q t := by
  intro i
  induction i with
  | zero => intro _; exact ⟨s, .zero s, h0, hq⟩
  | succ i ih =>
    intro hi
    obtain ⟨u, ru, hu, hqu⟩ := ih (by omega)
    obtain ⟨t, rt⟩ := hprog i (by omega) u hu hqu
    obtain ⟨ht, hqt⟩ := hbody i (by omega) u t hu hqu rt
    exact ⟨t, by rw [Nat.mul_succ]; exact runG_append ru rt, ht, hqt⟩

/-- **The counted loop, universal form**: from `Inv 0` and `Q`, EVERY run of `b * i` steps
(`i ≤ bound`) ends in `Inv i` and `Q`. -/
theorem counted_all (step : State → State → Prop) (b bound : Nat)
    (Inv : Nat → State → Prop) (Q : State → Prop)
    (hbody : ∀ i, i < bound → ∀ s t, Inv i s → Q s → RunG step b s t → Inv (i + 1) t ∧ Q t) :
    ∀ i, i ≤ bound → ∀ s t, Inv 0 s → Q s → RunG step (b * i) s t → Inv i t ∧ Q t := by
  intro i
  induction i with
  | zero => intro _ s t h0 hq r; cases r; exact ⟨h0, hq⟩
  | succ i ih =>
    intro hi s t h0 hq r
    rw [Nat.mul_succ] at r
    obtain ⟨u, ru, rt⟩ := runG_split r
    obtain ⟨hu, hqu⟩ := ih (by omega) s u h0 hq ru
    exact hbody i (by omega) u t hu hqu rt

end CertiFFI.Card.Rules.Release.Export.LineCert
