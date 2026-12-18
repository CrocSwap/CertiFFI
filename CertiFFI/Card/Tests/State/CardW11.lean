/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Prog
public import CertiFFI.Card.Tests.State.CardProgress
public import CertiFFI.Card.Rules.Release.Export.CardCore
public import CertiFFI.Card.Rules.Release.Export.CardRegArm
public import CertiFFI.Card.Tests.State.S3RebuildStartW11
public import IsaWitness.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Rules.Release.Export.SvebSiteMem
/-!
# IsaWitness.Release.Export.CardW11

Joint non-vacuity of the D2 chain (reviewer-2, R5 LOW-1). `progress_of_code` applies at the
concrete state `W11.st`, whose word is `0x91000000` (`ADD X0, X0, #0`):
- the S3 bundle comes from `start_of_entry_W11`;
- `QuietPend` from `quietPend_w11`;
- the code word from `code_st`;
- `FormRunOkAt` from `regArm` at the ADD-immediate form (fields `sf = 1`, everything else 0);
- `NonRaiserWord` from `nonRaiser_w11`.
So a user cycle exists from W11, with every hypothesis discharged.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardProgress
open CertiFFI.Card.Rules.Release.Export.CardRegArm
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardW11
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardCore
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Tests.State.W11

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := IsaWitness.Release.s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-- The ADD-immediate fields of `0x91000000`. -/
def addX : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨1#1, 0#5, 0#5, 0#12, 0#1⟩

theorem encode_addX :
    IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data.encode addX = 0x91000000#32 := by
  decide +kernel

theorem addImm_el (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields) (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x r).PSTATE.EL =
      r.PSTATE.EL := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult
    IsaWitness.Forms.Impl.Forms.AddSubImm.writeDst
  split <;> rfl

/-- **Joint W11 witness.** A user cycle exists from `W11.st`. -/
theorem userCycle_w11 (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ t, UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory st t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, sF, B⟩ := start_of_entry_W11 real
  have hst := CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st
  have hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 = 0x91000000#32 := by decide
  have hpc : st.regs._PC = 0#64 := by decide +kernel
  have H := B.H
  rw [hst] at H
  have hIn : InScope st st.regs._PC acc c := by cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF st :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, by rw [hpc]; decide,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have hfw : fetchWord? st st.regs._PC = some 0x91000000#32 := by
    rw [← hw]; exact CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code code_st
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hbt : st.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
  have hok : FormRunOkAt real IsaWitness.Release.Export.FormInventory.fullInventory st 0x91000000#32 :=
    CertiFFI.Card.Rules.Release.Export.CardRegArm.regArm
      (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
        (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl
      (fun _ _ h => h) _ IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl st 0x91000000#32
      (by decide +kernel) _ _ [3921, 3922, 3923]
      (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false addX)
      (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false addX) addX encode_addX
      (SvebM1b.btiCases_shape _ _ _ addX _ _ _ (KitL1.addSubImm_prog false false addX) real)
      (addImm_el addX)
      (fun _ _ _ reach s' hs' => by
        have h := SvebM1b.site_bti hS4
          IsaWitness.Forms.Impl.Forms.AddSubImm.Add.form.seeIndex H reach hbt
        unfold btiFault at h ⊢; rw [hs']; exact h)
      hS4 H
  have hq : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend (seeReset st).regs := by
    rw [hst]; exact CertiFFI.Card.Rules.Release.Export.CardProgress.quietPend_w11
  have B' := B
  rw [hst] at hq
  exact progress_of_code B.H B.hcs B.hWR B.hRS (by rw [hst]; exact hq) 0x91000000#32
    (by rw [hst]; exact hfw) (by rw [hst]; exact sc) (by rw [hst]; exact hok)
    CertiFFI.Card.Rules.Release.Export.CardNoRetry.nonRaiser_w11 (fun _ _ h => h)

end CertiFFI.Card.Rules.Release.Export.CardW11
end
