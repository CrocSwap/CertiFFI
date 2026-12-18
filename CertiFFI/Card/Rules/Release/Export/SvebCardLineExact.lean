/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
/-!
# [X] Straight-line entry to return in exactly `n` steps (CT0 O16, export)

`line_entryToReturn_exact`: `SvebCardKit.line_entryToReturn` with the step count fixed. Under the
same hypotheses (each body step from index `k < n - 1` reaches index `k + 1`, the last reaches
`ret`, progress on the line under the oracle `Q`, `Q` kept), a run from index 0 reaches `ret` with
the final invariant in exactly `n` steps. CT0's claim is about `RunG … 35` runs (entry to the
card's `RET`), so its run-existence fact needs the count, not just some run.
-/
@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.RunG
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.UserView
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b

/-- From index `k` (with `k + j = n - 1`), a run of exactly `j + 1` steps reaches `ret`. -/
private theorem line_from (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hprog : StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q)
    (hkeep : OracleKeptG step Q) :
    ∀ (j k : Nat) (s : State), k + j = n - 1 → k < n →
      s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s → Q s →
      ∃ t, RunG step (j + 1) s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  intro j
  induction j with
  | zero =>
    intro k s hkj hk hpc hI hq
    obtain ⟨u, hu⟩ := hprog (base + BitVec.ofNat 64 (4 * k)) s ⟨k, hk, rfl⟩ hpc
      (Or.inl ⟨k, hk, rfl, hI⟩) hq
    have hk1 : k = n - 1 := by omega
    subst hk1
    obtain ⟨hr, hf⟩ := hlast s u hpc hI hu
    exact ⟨u, RunG.succ hu (RunG.zero u), hr, hf, hkeep s u hu hq⟩
  | succ j ih =>
    intro k s hkj hk hpc hI hq
    obtain ⟨u, hu⟩ := hprog (base + BitVec.ofNat 64 (4 * k)) s ⟨k, hk, rfl⟩ hpc
      (Or.inl ⟨k, hk, rfl, hI⟩) hq
    obtain ⟨hpu, hIu⟩ := hbody k s u (by omega) hpc hI hu
    obtain ⟨t, hr, hret, hf, hqt⟩ :=
      ih (k + 1) u (by omega) (by omega) hpu hIu (hkeep s u hu hq)
    exact ⟨t, RunG.succ hu hr, hret, hf, hqt⟩

/-- **Straight-line entry to return, exactly `n` steps.** -/
theorem line_entryToReturn_exact (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop) (hn0 : 0 < n)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hprog : StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q)
    (hkeep : OracleKeptG step Q)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv 0 s) (hq : Q s) :
    ∃ t, RunG step n s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  obtain ⟨t, hr, hret, hf, hqt⟩ := line_from step base ret n Inv Fin Q hbody hlast hprog hkeep
    (n - 1) 0 s (by omega) hn0 (by simp [hpc]) h0 hq
  have e : n - 1 + 1 = n := by omega
  rw [e] at hr
  exact ⟨t, hr, hret, hf, hqt⟩

end CertiFFI.Card.Rules.Release.Export.SvebM1b
