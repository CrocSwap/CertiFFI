/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LoopRun
/-!
# `Release.Export.LineCert.LoopRule`: the Ph2 loop rule over any step relation

D2286/D2309 Ph2 (statement agreed with pipeline 2026-12-17): a loop of `bound` iterations whose
iteration `i` takes `body i` steps, with an invariant `Inv i` at each iteration boundary, a variant
(`bound - i` there), an oracle `Q` threaded as `line_run` threads `QuietPend`, and a frame
relation holding on every prefix of every iteration (the field shape of LNSym `CountedLoop.Rule`
and the machine-generic `Leakage.Iteration.Rule`). Progress (`progress`: an iteration's run
exists) and safety (`iterate`: every iteration run reaches the next invariant) are separate
fields.

* `loop_run`: from `Inv 0` and `Q`, a run of `cost body bound` steps to `Inv bound`, `Q`, the
  frame and variant 0;
* `loop_run_all`: EVERY run of `cost body i` steps (`i ≤ bound`) ends in `Inv i`, `Q`, the frame;
* `loop_variant`: there the variant is `bound - i`;
* `loop_prefix`: every run of any length up to the loop's ends framed;
* `loop_prefix_exists`: every prefix length has a run (error-free on every prefix: the step
  relation relates only successful cycles).

The rule covers the `bound` iterations only: `Inv bound` is its sole postcondition. The loop's
exit (the not-taken back edge and whatever follows) and its frame are the caller's obligation,
from `Inv bound`; `LoopExit.loop_then_exit` composes the rule with a straight-line exit.
-/
@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.RunG
open IsaWitness.Std IsaWitness.Std.Cycle

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The steps of the first `i` iterations. -/
def cost (body : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => cost body i + body i

@[simp] theorem cost_zero (body : Nat → Nat) : cost body 0 = 0 := rfl

@[simp] theorem cost_succ (body : Nat → Nat) (i : Nat) :
    cost body (i + 1) = cost body i + body i := rfl

/-- A constant body (`NativeLoopView.counted`): `b * i` steps. -/
theorem cost_const (b i : Nat) : cost (fun _ => b) i = b * i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cost_succ, ih, Nat.mul_succ]

theorem cost_mono (body : Nat → Nat) {i j : Nat} (h : i ≤ j) : cost body i ≤ cost body j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [cost_succ]; omega

/-- **The loop rule** (D2286 Ph2). -/
structure LoopRule (step : State → State → Prop) (bound : Nat) (body : Nat → Nat)
    (Inv : Nat → State → Prop) (variant : State → Nat) (Frame : State → State → Prop)
    (Q : State → Prop) : Prop where
  positive : ∀ i, i < bound → 0 < body i
  ranking : ∀ i, i ≤ bound → ∀ s, Inv i s → variant s = bound - i
  progress : ∀ i, i < bound → ∀ s, Inv i s → Q s → ∃ t, RunG step (body i) s t
  iterate : ∀ i, i < bound → ∀ s t, Inv i s → Q s → RunG step (body i) s t → Inv (i + 1) t ∧ Q t
  frames : ∀ i, i < bound → ∀ s, Inv i s → Q s → ∀ m, m ≤ body i → ∀ t, RunG step m s t →
    Frame s t
  frameRefl : ∀ s, Frame s s
  frameTrans : ∀ a b c, Frame a b → Frame b c → Frame a c

variable {step : State → State → Prop} {bound : Nat} {body : Nat → Nat}
  {Inv : Nat → State → Prop} {variant : State → Nat} {Frame : State → State → Prop}
  {Q : State → Prop}

/-- **Every iteration-boundary run** (universal): from `Inv 0` and `Q`, every run of
`cost body i` steps (`i ≤ bound`) ends in `Inv i` and `Q`, framed. -/
theorem loop_run_all (R : LoopRule step bound body Inv variant Frame Q) :
    ∀ i, i ≤ bound → ∀ s t, Inv 0 s → Q s → RunG step (cost body i) s t →
      Inv i t ∧ Q t ∧ Frame s t := by
  intro i
  induction i with
  | zero => intro _ s t h0 hq r; cases r; exact ⟨h0, hq, R.frameRefl s⟩
  | succ i ih =>
    intro hi s t h0 hq r
    rw [cost_succ] at r
    obtain ⟨u, ru, rt⟩ := runG_split r
    obtain ⟨hu, hqu, hfu⟩ := ih (by omega) s u h0 hq ru
    obtain ⟨ht, hqt⟩ := R.iterate i (by omega) u t hu hqu rt
    exact ⟨ht, hqt, R.frameTrans _ _ _ hfu
      (R.frames i (by omega) u hu hqu _ (Nat.le_refl _) t rt)⟩

/-- **The loop run** (progress): from `Inv 0` and `Q`, a run of `cost body bound` steps to
`Inv bound` and `Q`, framed, with variant 0. -/
theorem loop_run (R : LoopRule step bound body Inv variant Frame Q) (s : State) (h0 : Inv 0 s)
    (hq : Q s) :
    ∃ t, RunG step (cost body bound) s t ∧ Inv bound t ∧ Q t ∧ Frame s t ∧ variant t = 0 := by
  have key : ∀ i, i ≤ bound → ∃ t, RunG step (cost body i) s t ∧ Inv i t ∧ Q t := by
    intro i
    induction i with
    | zero => intro _; exact ⟨s, .zero s, h0, hq⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, ru, hu, hqu⟩ := ih (by omega)
      obtain ⟨t, rt⟩ := R.progress i (by omega) u hu hqu
      obtain ⟨ht, hqt⟩ := R.iterate i (by omega) u t hu hqu rt
      exact ⟨t, by rw [cost_succ]; exact runG_append ru rt, ht, hqt⟩
  obtain ⟨t, rt, ht, hqt⟩ := key bound (Nat.le_refl _)
  refine ⟨t, rt, ht, hqt, (loop_run_all R bound (Nat.le_refl _) s t h0 hq rt).2.2, ?_⟩
  rw [R.ranking bound (Nat.le_refl _) t ht, Nat.sub_self]

/-- **The variant at every iteration boundary** of every run is `bound - i`. -/
theorem loop_variant (R : LoopRule step bound body Inv variant Frame Q) :
    ∀ i, i ≤ bound → ∀ s t, Inv 0 s → Q s → RunG step (cost body i) s t →
      variant t = bound - i := fun i hi s t h0 hq r =>
  R.ranking i hi t (loop_run_all R i hi s t h0 hq r).1

/-- **Every prefix is framed** (all-prefix frame): from `Inv 0` and `Q`, every run of at most
`cost body bound` steps ends framed. -/
theorem loop_prefix (R : LoopRule step bound body Inv variant Frame Q) :
    ∀ m, m ≤ cost body bound → ∀ s t, Inv 0 s → Q s → RunG step m s t → Frame s t := by
  have key : ∀ i, i ≤ bound → ∀ m, m ≤ cost body i → ∀ s t, Inv 0 s → Q s →
      RunG step m s t → Frame s t := by
    intro i
    induction i with
    | zero =>
      intro _ m hm s t _ _ r
      obtain rfl : m = 0 := by simpa using hm
      cases r
      exact R.frameRefl s
    | succ i ih =>
      intro hi m hm s t h0 hq r
      by_cases hle : m ≤ cost body i
      · exact ih (by omega) m hle s t h0 hq r
      · rw [cost_succ] at hm
        obtain ⟨u, ru, rt⟩ := runG_split (a := cost body i) (b := m - cost body i)
          (by rw [Nat.add_sub_cancel' (by omega)]; exact r)
        obtain ⟨hu, hqu, hfu⟩ := loop_run_all R i (by omega) s u h0 hq ru
        exact R.frameTrans _ _ _ hfu (R.frames i (by omega) u hu hqu _ (by omega) t rt)
  exact key bound (Nat.le_refl _)

/-- **Every prefix runs** (error-free on every prefix): from `Inv 0` and `Q`, every length up to
`cost body bound` has a run. -/
theorem loop_prefix_exists (R : LoopRule step bound body Inv variant Frame Q) (s : State)
    (h0 : Inv 0 s) (hq : Q s) : ∀ m, m ≤ cost body bound → ∃ t, RunG step m s t := by
  intro m hm
  obtain ⟨t, rt, -⟩ := loop_run R s h0 hq
  exact runG_prefix rt hm

end CertiFFI.Card.Rules.Release.Export.LineCert
