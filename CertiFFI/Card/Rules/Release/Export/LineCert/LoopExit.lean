/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LoopRule
/-!
# `Release.Export.LineCert.LoopExit`: a loop followed by its exit line (Ph2 P3)

D2286 Ph2 P3 (LNSym `CountedLoop` `loop_then_exit` / `append_exit`, idea only): a `LoopRule`
whose final invariant puts the state at the start of a straight-line exit line (`hbridge`),
followed by that line. The line's hypotheses are `line_fromR`'s (progress form,
`loop_then_exit`) and `line_all`'s (universal form, `loop_then_exit_all`) verbatim; the oracle
`Q` is the loop's and the line's (as `line_run` threads `QuietPend`). Generic in the step
relation; the `UserCycle` / `line_run` instance is for the first real loop (pipeline's witgen
loop family).
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Rules.Release.Export.SvebM1b

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {step : State → State → Prop} {bound : Nat} {body : Nat → Nat}
  {InvL : Nat → State → Prop} {variant : State → Nat} {Frame : State → State → Prop}
  {Q : State → Prop}

/-- **Loop, then exit line** (progress): from the loop's `InvL 0` and `Q`, a run of
`cost body bound + n` steps to the line's exit `ret` with `Fin` and `Q`. -/
theorem loop_then_exit (R : LoopRule step bound body InvL variant Frame Q)
    (base ret : BitVec 64) (n : Nat) (hn : 0 < n) (Inv : Nat → State → Prop) (Fin : State → Prop)
    (hbridge : ∀ u, InvL bound u → Q u → u.regs._PC = base ∧ Inv 0 u)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hprog : StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t)
    (s : State) (h0 : InvL 0 s) (hq : Q s) :
    ∃ t, RunG step (cost body bound + n) s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  obtain ⟨u, ru, hu, hqu, -⟩ := loop_run R s h0 hq
  obtain ⟨hpc, hI0⟩ := hbridge u hu hqu
  obtain ⟨t, rt, hret, hf, hqt⟩ := line_fromR step base ret n Inv Fin Q hbody hlast hprog hkeep
    (n - 1) 0 u (by omega) hn (by simpa using hpc) hI0 hqu
  rw [show n - 1 + 1 = n by omega] at rt
  exact ⟨t, runG_append ru rt, hret, hf, hqt⟩

/-- **Loop, then exit line** (universal): from the loop's `InvL 0` and `Q`, EVERY run of
`cost body bound + n` steps ends at `ret` with `Fin` and `Q`. -/
theorem loop_then_exit_all (R : LoopRule step bound body InvL variant Frame Q)
    (base ret : BitVec 64) (n : Nat) (hn : 0 < n) (Inv : Nat → State → Prop) (Fin : State → Prop)
    (hbridge : ∀ u, InvL bound u → Q u → u.regs._PC = base ∧ Inv 0 u)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t)
    (s : State) (h0 : InvL 0 s) (hq : Q s) :
    ∀ t, RunG step (cost body bound + n) s t → t.regs._PC = ret ∧ Fin t ∧ Q t := by
  intro t r
  obtain ⟨u, ru, rt⟩ := runG_split r
  obtain ⟨hu, hqu, -⟩ := loop_run_all R bound (Nat.le_refl _) s u h0 hq ru
  obtain ⟨hpc, hI0⟩ := hbridge u hu hqu
  exact line_all step base ret n hn Inv Fin Q hbody hlast hkeep u hpc hI0 hqu t rt

end CertiFFI.Card.Rules.Release.Export.LineCert
