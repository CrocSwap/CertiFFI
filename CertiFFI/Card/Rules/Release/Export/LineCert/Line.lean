/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
/-!
# `Release.Export.LineCert.Line`: runs of a straight-line line over any step relation

`line_fromR` (l6-contract's W4a `W4aCardRun.line_fromR`, generic in the step relation, moved here
unchanged): per-index body steps, the last step and progress give `RunG step n s t` with `t` at
the exit. `line_prefix` and `line_all` are the universal companions (reviewer-2 MED): EVERY run of
length `n` ends at the exit, and every shorter run stays on the line. `runG_snoc` / `runG_unsnoc`
split a run at its last step. No model hypotheses: the step relation is a parameter.
-/
@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.RunG
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User
open CertiFFI.Card.Rules.Release.Export.SvebM1b

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

theorem runG_snoc {step : State → State → Prop} {m : Nat} {s u t : State}
    (r : RunG step m s u) (h : step u t) : RunG step (m + 1) s t := by
  induction r with
  | zero => exact .succ h (.zero _)
  | succ h1 _ ih => exact .succ h1 (ih h)

/-- **The line run** for any step relation (l6's `line_fromR`). -/
theorem line_fromR (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hprog : StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) :
    ∀ (j k : Nat) (s : State), k + j = n - 1 → k < n →
      s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s → Q s →
      ∃ t, RunG step (j + 1) s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  intro j
  induction j with
  | zero =>
    intro k s hkj hk hpc hI hq
    obtain ⟨u, hu⟩ := hprog (base + BitVec.ofNat 64 (4 * k)) s ⟨k, hk, rfl⟩ hpc
      (Or.inl ⟨k, hk, rfl, hI⟩) hq
    have hq' := hkeep k s u hk hpc hI hu hq
    have hk1 : k = n - 1 := by omega
    subst hk1
    obtain ⟨hret, hf⟩ := hlast s u hpc hI hu
    exact ⟨u, RunG.succ hu (RunG.zero u), hret, hf, hq'⟩
  | succ j ih =>
    intro k s hkj hk hpc hI hq
    obtain ⟨u, hu⟩ := hprog (base + BitVec.ofNat 64 (4 * k)) s ⟨k, hk, rfl⟩ hpc
      (Or.inl ⟨k, hk, rfl, hI⟩) hq
    obtain ⟨hpu, hIu⟩ := hbody k s u (by omega) hpc hI hu
    obtain ⟨t, hrt, hret, hf, hqt⟩ :=
      ih (k + 1) u (by omega) (by omega) hpu hIu (hkeep k s u hk hpc hI hu hq)
    exact ⟨t, RunG.succ hu hrt, hret, hf, hqt⟩

/-- Peel the last step off a run. -/
theorem runG_unsnoc {step : State → State → Prop} :
    ∀ {m : Nat} {s t : State}, RunG step (m + 1) s t → ∃ u, RunG step m s u ∧ step u t := by
  intro m
  induction m with
  | zero =>
    intro s t r
    cases r with
    | succ h r0 => cases r0; exact ⟨s, .zero s, h⟩
  | succ m ih =>
    intro s t r
    cases r with
    | succ h r' =>
      obtain ⟨v, rv, hv⟩ := ih r'
      exact ⟨v, .succ h rv, hv⟩

/-- **Every prefix of every run stays on the line** (for any step relation): from index `k` with
`Inv k` and `Q`, any `m`-step run with `k + m < n` ends at index `k + m` with `Inv (k + m)` and
`Q`. Uses only the universal body step and the oracle keep. -/
theorem line_prefix (step : State → State → Prop) (base : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Q : State → Prop)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) :
    ∀ {m : Nat} {s t : State}, RunG step m s t → ∀ k, k + m < n →
      s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s → Q s →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + m)) ∧ Inv (k + m) t ∧ Q t := by
  intro m s t r
  induction r with
  | zero s => intro k _ hpc hI hq; exact ⟨hpc, hI, hq⟩
  | @succ m s u t h r ih =>
    intro k hk hpc hI hq
    obtain ⟨hpu, hIu⟩ := hbody k s u (by omega) hpc hI h
    have hqu := hkeep k s u (by omega) hpc hI h hq
    obtain ⟨hpt, hIt, hqt⟩ := ih (k + 1) (by omega) hpu hIu hqu
    rw [show k + (m + 1) = k + 1 + m by omega]
    exact ⟨hpt, hIt, hqt⟩

/-- **Every run of length `n` from the entry ends at the exit** (for any step relation; the
universal companion of `line_fromR`, reviewer-2 MED): with `Inv 0` and `Q` at `base`, every
`n`-step run reaches `ret` with `Fin` and `Q`. -/
theorem line_all (step : State → State → Prop) (base ret : BitVec 64) (n : Nat) (hn : 0 < n)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv 0 s) (hq : Q s) :
    ∀ t, RunG step n s t → t.regs._PC = ret ∧ Fin t ∧ Q t := by
  intro t r
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, ru, hu⟩ := runG_unsnoc r
  have hpc0 : s.regs._PC = base + BitVec.ofNat 64 (4 * 0) := by simpa using hpc
  obtain ⟨hpu, hIu, hqu⟩ :=
    line_prefix step base (m + 1) Inv Q hbody hkeep ru 0 (by omega) hpc0 h0 hq
  rw [Nat.zero_add] at hpu hIu
  obtain ⟨hret, hf⟩ := hlast u t (by rw [Nat.add_sub_cancel]; exact hpu)
    (by rw [Nat.add_sub_cancel]; exact hIu) hu
  exact ⟨hret, hf, hkeep m u t (by omega) hpu hIu hu hqu⟩

end CertiFFI.Card.Rules.Release.Export.LineCert
