/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunD2049SvebKit24
public import IsaWitness.Release.Export.D2049.SvebKit24Defs
public import CertiFFI.Card.Tests.State.W11.ReadableStart
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.TwoRunCardNoRetryG
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.D2049.RatCarrier
/-!
# `Release.Export.D2049.SvebKit24`: D2049 witnesses for `noSee_of_nonRaiser(G)` (D2189 P1)

A real non-SEE program error: the hinted conditional branch `BC.cond` (`Forms.Branch.BCCond`),
which is not a SEE raiser, run in its `FEAT_BTI = false` case at `W11.st`. W11's chip does not
implement `FEAT_HBC`, so the program sets SEE, takes the `FEAT_HBC` test's else branch and raises
`Error_Undefined` (an UNDEFINED, not a SEE). The form's witness is the inventory's own entry
(`fullInventory`, and `canon I0 hI0` for the generic statement via `SvebM1b.canon_eq_full`).
-/
open IsaWitness.Release.Export.D2049.SvebKit24 (bcCond_notRaiser caseOff_mem csOff fullInventory_bcCond wBC)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.SveV1Closed
open IsaWitness.Release.Export.SvebM1b
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl
open IsaWitness.Release.Export.Retry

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
  haveI := IsaWitness.Release.Export.SveV1Closed.missingSysValid
  have hc : IsaWitness.Forms.Export.Inventory.canon IsaWitness.Release.Export.SveV1Closed.I0
      IsaWitness.Release.Export.SveV1Closed.hI0 = fullInventory :=
    IsaWitness.Release.Export.SvebM1b.canon_eq_full _ _
  refine ⟨_, _, IsaWitness.Release.Export.SveV1Closed.I0,
    IsaWitness.Release.Export.SveV1Closed.hI0,
    IsaWitness.Release.Export.SveV1Closed.missingSysValid, Forms.Branch.BCCond.form,
    bcCond_notRaiser, wBC, csOff, (⟨0, 0⟩ : Forms.Branch.BCCond.Fields),
    CertiFFI.Card.Tests.State.W11.st, s1, e, ?_, caseOff_mem, run⟩
  rw [hc]
  exact fullInventory_bcCond

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit24
