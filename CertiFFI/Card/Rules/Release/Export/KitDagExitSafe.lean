/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitDagExit

/-!
# `Release.Export.KitDagExitSafe`: step safety for bodies with several exits (Cards 2 gap 8)

The safety twin of `KitDagExit.dag_entryToExit` (reviewer-3 (c)): a card's safety claims
(`card_stepSafe`, `card_safe`, `card_noEscape`) go through `StepSafeG … ret`, which has one exit.
`StepSafeX` is `StepSafeG` with the card's exit list in place of `ret`: from a body PC with the
invariant, a step keeps the invariant and lands at an exit (with its predicate) or in the body at
a lower rank. `stepSafe_dagX` proves it for forward-branch bodies from `dag_entryToExit`'s
`hstep`, given that no exit PC is a body PC (`hout`, as `stepSafe_dag`'s). `stepSafeX_single`:
for `exits = [(ret, Fin)]` it is `StepSafeG` over `LineI`.
-/

@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- The forward-branch invariant with exits: at body index `k` the body invariant, at an exit PC
that exit's predicate. -/
def LineIX (base : BitVec 64) (n : Nat) (exits : List (BitVec 64 × (State → Prop)))
    (Inv : Nat → State → Prop) (pc : BitVec 64) (s : State) : Prop :=
  (∃ k, k < n ∧ pc = base + BitVec.ofNat 64 (4 * k) ∧ Inv k s) ∨ ExitAt exits pc s

/-- Step safety for a code region with an exit list (`StepSafeG` with `ExitAt exits` for
`= ret`). -/
def StepSafeX (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat)
    (exits : List (BitVec 64 × (State → Prop))) : Prop :=
  ∀ pc s t, inRegion pc → s.regs._PC = pc → I pc s → step s t →
    I t.regs._PC t ∧
      (ExitAt exits t.regs._PC t ∨ (inRegion t.regs._PC ∧ rank t.regs._PC t < rank pc s))

/-- **Forward-branch step safety with exits.** Each body step from index `k` reaches a later index
`j` (`k < j < n`) with `Inv j`, or an exit with its predicate; no exit PC is a body PC. -/
theorem stepSafe_dagX (step : State → State → Prop) (base : BitVec 64) (n : Nat)
    (exits : List (BitVec 64 × (State → Prop))) (Inv : Nat → State → Prop)
    (hn : 4 * n < 2 ^ 64) (hout : ∀ e ∈ exits, ¬ InLine base n e.1)
    (hstep : ∀ k s t, k < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t →
        (∃ j, k < j ∧ j < n ∧ t.regs._PC = base + BitVec.ofNat 64 (4 * j) ∧ Inv j t) ∨
          ExitAt exits t.regs._PC t) :
    StepSafeX step (LineIX base n exits Inv) (InLine base n) (lineRank base n) exits := by
  intro pc s t hin hpc hI hst
  rcases hI with ⟨k, hk, hpck, hinv⟩ | ⟨e, he, hep, _⟩
  · subst hpck
    rcases hstep k s t hk hpc hinv hst with ⟨j, hkj, hj, htp, hti⟩ | hx
    · refine ⟨Or.inl ⟨j, hj, htp, hti⟩, Or.inr ⟨⟨j, hj, htp⟩, ?_⟩⟩
      simp only [lineRank, htp, idx_of hn hj, idx_of hn hk]
      omega
    · exact ⟨Or.inr hx, Or.inl hx⟩
  · exact absurd (hep ▸ hin) (hout e he)

/-- **One exit.** For `exits = [(ret, Fin)]`, `StepSafeX` over `LineIX` gives `StepSafeG` over
`LineI` (so `stepSafe_dag`'s claims follow). -/
theorem stepSafeX_single (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop)
    (h : StepSafeX step (LineIX base n [(ret, Fin)] Inv) (InLine base n) (lineRank base n)
      [(ret, Fin)]) :
    StepSafeG step (LineI base n ret Inv Fin) (InLine base n) (lineRank base n) ret := by
  have toX : ∀ pc s, LineI base n ret Inv Fin pc s → LineIX base n [(ret, Fin)] Inv pc s :=
    fun pc s hI => hI.imp id (fun ⟨hr, hf⟩ => ⟨(ret, Fin), List.mem_singleton_self _, hr.symm, hf⟩)
  have ofX : ∀ pc s, LineIX base n [(ret, Fin)] Inv pc s → LineI base n ret Inv Fin pc s := by
    intro pc s hI
    rcases hI with hb | ⟨e, he, hep, het⟩
    · exact Or.inl hb
    · rw [List.mem_singleton] at he
      subst he
      exact Or.inr ⟨hep.symm, het⟩
  intro pc s t hin hpc hI hst
  obtain ⟨hIt, hx⟩ := h pc s t hin hpc (toX pc s hI) hst
  refine ⟨ofX _ _ hIt, hx.imp (fun ⟨e, he, hep, _⟩ => ?_) id⟩
  rw [List.mem_singleton] at he
  subst he
  exact hep.symm

end CertiFFI.Card.Rules.Release.Export.SvebM1b
