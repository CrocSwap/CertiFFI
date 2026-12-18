/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.ReadableStart
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.CardNoRetryG
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
/-!
# `Release.Export.D2049.SvebKit24`: D2049 witnesses for `noSee_of_nonRaiser(G)` (D2189 P1)

A real non-SEE program error: the hinted conditional branch `BC.cond` (`Forms.Branch.BCCond`),
which is not a SEE raiser, run in its `FEAT_BTI = false` case at `W11.st`. W11's chip does not
implement `FEAT_HBC`, so the program sets SEE, takes the `FEAT_HBC` test's else branch and raises
`Error_Undefined` (an UNDEFINED, not a SEE). The form's witness is the inventory's own entry
(`fullInventory`, and `canon I0 hI0` for the generic statement via `SvebM1b.canon_eq_full`).
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl
open CertiFFI.Card.Execution.Release.Export.Retry

/-- `BC.cond`'s inventory entry is its form data's witness. -/
theorem fullInventory_bcCond : fullInventory Forms.Branch.BCCond.form =
    some (fullInstance.valid Forms.Branch.BCCond.form Forms.Branch.BCCond.data rfl).toWitness := by
  have eq : fullInstance.data Forms.Branch.BCCond.form = some Forms.Branch.BCCond.data := rfl
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
  split
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans eq)
    rfl
  · rename_i hd
    rw [eq] at hd
    cases hd

/-- The `FEAT_BTI = false` case is one of `BC.cond`'s cases. -/
theorem caseOff_mem : IsaWitness.Std.EodCases.caseB Forms.Branch.BCCond.body
    Forms.Branch.BCCond.form.seeIndex [] false ∈
    (fullInstance.valid Forms.Branch.BCCond.form Forms.Branch.BCCond.data
      rfl).toWitness.spec.cases :=
  List.mem_cons_self

/-- At `W11.st` (no `FEAT_HBC`) the case raises `Error_Undefined`, for every `real`. -/
theorem caseOff_run {real : Type} [Sail.SailReal real] : ∃ (s1 : State) (e : ArmFull.exception),
    ((IsaWitness.Std.EodCases.caseB Forms.Branch.BCCond.body Forms.Branch.BCCond.form.seeIndex []
      false).prog real (⟨0, 0⟩ : Forms.Branch.BCCond.Fields)).run
      CertiFFI.Card.Tests.State.W11.st = .error (.User e) s1 := by
  simp only [IsaWitness.Std.EodCases.caseB, IsaWitness.Std.BtiStep.decodePrefix,
    IsaWitness.Std.BtiStep.bumps, List.foldr, Forms.Branch.BCCond.body,
    IsaWitness.Std.Prog.run_setRegs, IsaWitness.Std.Prog.run_test]
  split
  · rename_i h
    exact absurd h (by decide +kernel)
  · exact ⟨_, _, IsaWitness.Std.Prog.run_raise _ _⟩

/-- `BC.cond`'s inventory witness. -/
abbrev wBC : FormWitness Forms.Branch.BCCond.form :=
  (fullInstance.valid Forms.Branch.BCCond.form Forms.Branch.BCCond.data rfl).toWitness

/-- Its `FEAT_BTI = false` case. -/
abbrev csOff : Case Forms.Branch.BCCond.Fields :=
  IsaWitness.Std.EodCases.caseB Forms.Branch.BCCond.body Forms.Branch.BCCond.form.seeIndex [] false

/-- `BC.cond` is not a SEE raiser. -/
theorem bcCond_notRaiser :
    Forms.Branch.BCCond.form ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18 := by
  decide

/-- D2049 joint witness of `CardNoRetry.noSee_of_nonRaiser`. -/
theorem w_noSee_of_nonRaiser {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real] :
    ∃ (f : Form), f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18 ∧
      ∃ (W : FormWitness f) (cs : Case W.spec.Fields) (x : W.spec.Fields) (sX s1 : State)
        (e : ArmFull.exception),
        fullInventory f = some W ∧ cs ∈ W.spec.cases ∧
          (cs.prog real x).run sX = .error (.User e) s1 := by
  obtain ⟨s1, e, run⟩ := caseOff_run (real := real)
  exact ⟨Forms.Branch.BCCond.form, bcCond_notRaiser, wBC, csOff,
    (⟨0, 0⟩ : Forms.Branch.BCCond.Fields), CertiFFI.Card.Tests.State.W11.st, s1, e,
    fullInventory_bcCond, caseOff_mem, run⟩

/-- D2049 joint witness of `CardNoRetryG.noSee_of_nonRaiserG`: the export instance `I0`. -/
theorem w_noSee_of_nonRaiserG {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real] :
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V) (f : Form),
      f ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18 ∧
      ∃ (W : FormWitness f) (cs : Case W.spec.Fields) (x : W.spec.Fields) (sX s1 : State)
        (e : ArmFull.exception),
        IsaWitness.Forms.Export.Inventory.canon I hI f = some W ∧ cs ∈ W.spec.cases ∧
          (cs.prog real x).run sX = .error (.User e) s1 := by
  obtain ⟨s1, e, run⟩ := caseOff_run (real := real)
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid
  have hc : IsaWitness.Forms.Export.Inventory.canon CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0
      CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0 = fullInventory :=
    CertiFFI.Card.Rules.Release.Export.SvebM1b.canon_eq_full _ _
  refine ⟨_, _, CertiFFI.Card.Rules.Release.Export.SveV1Closed.I0,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.hI0,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.missingSysValid, Forms.Branch.BCCond.form,
    bcCond_notRaiser, wBC, csOff, (⟨0, 0⟩ : Forms.Branch.BCCond.Fields),
    CertiFFI.Card.Tests.State.W11.st, s1, e, ?_, caseOff_mem, run⟩
  rw [hc]
  exact fullInventory_bcCond

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
