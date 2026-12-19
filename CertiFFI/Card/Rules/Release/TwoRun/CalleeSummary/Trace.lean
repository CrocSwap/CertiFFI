/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TraceDefs
public import CertiFFI.Card.Rules.Release.Export.LineCert.Line
/-!
# `Release.TwoRun.CalleeSummary.Trace`: runs along a fixed PC trace, for any step relation

A callee's fast path is a fixed sequence of PCs `pcs 0, …, pcs (n - 1)` (taken and untaken
branches, calls into fast-path callees, and backward branches all included), ended by a final
step (`RET`). `LineCert.line_fromR` needs `pcs k = base + 4k`; here the PCs are arbitrary.

* `trace_run`: per-index body steps, the last step and per-index progress give an `n`-step run
  ending in `Fin`.
* `trace_prefix`: every `m`-step run with `m < n` ends at `pcs m` with `Inv m`.
* `trace_all`: every `n`-step run ends in `Fin`.

No model hypotheses: the step relation is a parameter.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false

section Trace
variable (step : State → State → Prop) (pcs : Nat → BitVec 64) (n : Nat)
  (Inv : Nat → State → Prop) (Fin : State → Prop)

theorem trace_prefix (hbody : TraceBody step pcs n Inv) :
    ∀ {m : Nat} {s t : State}, RunG step m s t → ∀ k, k + m < n →
      s.regs._PC = pcs k → Inv k s → t.regs._PC = pcs (k + m) ∧ Inv (k + m) t := by
  intro m s t r
  induction r with
  | zero s => intro k _ hpc hI; exact ⟨hpc, hI⟩
  | @succ m s u t h r ih =>
    intro k hk hpc hI
    obtain ⟨hpu, hIu⟩ := hbody k s u (by omega) hpc hI h
    obtain ⟨hpt, hIt⟩ := ih (k + 1) (by omega) hpu hIu
    rw [show k + (m + 1) = k + 1 + m by omega]
    exact ⟨hpt, hIt⟩

theorem trace_run_from (hbody : TraceBody step pcs n Inv) (hlast : TraceLast step pcs n Inv Fin)
    (hprog : TraceProg step pcs n Inv) :
    ∀ (j k : Nat) (s : State), k + j = n - 1 → k < n → s.regs._PC = pcs k → Inv k s →
      ∃ t, RunG step (j + 1) s t ∧ Fin t := by
  intro j
  induction j with
  | zero =>
    intro k s hkj hk hpc hI
    obtain ⟨u, hu⟩ := hprog k s hk hpc hI
    have hk1 : k = n - 1 := by omega
    subst hk1
    exact ⟨u, RunG.succ hu (RunG.zero u), hlast s u hpc hI hu⟩
  | succ j ih =>
    intro k s hkj hk hpc hI
    obtain ⟨u, hu⟩ := hprog k s hk hpc hI
    obtain ⟨hpu, hIu⟩ := hbody k s u (by omega) hpc hI hu
    obtain ⟨t, hrt, hf⟩ := ih (k + 1) u (by omega) (by omega) hpu hIu
    exact ⟨t, RunG.succ hu hrt, hf⟩

/-- **The trace run**: from `pcs 0` with `Inv 0`, an `n`-step run ending in `Fin`. -/
theorem trace_run (hn : 0 < n) (hbody : TraceBody step pcs n Inv)
    (hlast : TraceLast step pcs n Inv Fin) (hprog : TraceProg step pcs n Inv)
    (s : State) (hpc : s.regs._PC = pcs 0) (h0 : Inv 0 s) :
    ∃ t, RunG step n s t ∧ Fin t := by
  obtain ⟨t, hr, hf⟩ := trace_run_from step pcs n Inv Fin hbody hlast hprog (n - 1) 0 s
    (by omega) hn hpc h0
  exact ⟨t, by rwa [show n - 1 + 1 = n by omega] at hr, hf⟩

/-- **Every trace run ends in `Fin`**: from `pcs 0` with `Inv 0`, every `n`-step run. -/
theorem trace_all (hn : 0 < n) (hbody : TraceBody step pcs n Inv)
    (hlast : TraceLast step pcs n Inv Fin) (s : State) (hpc : s.regs._PC = pcs 0)
    (h0 : Inv 0 s) : ∀ t, RunG step n s t → Fin t := by
  intro t r
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, ru, hu⟩ := CertiFFI.Card.Rules.Release.Export.LineCert.runG_unsnoc r
  obtain ⟨hpu, hIu⟩ := trace_prefix step pcs (m + 1) Inv hbody ru 0 (by omega) hpc h0
  rw [Nat.zero_add] at hpu hIu
  exact hlast u t (by rw [Nat.add_sub_cancel]; exact hpu) (by rw [Nat.add_sub_cancel]; exact hIu) hu

end Trace
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
