/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordWitness

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std.UserView (StepReady)
set_option autoImplicit false

/-! ## D2049 witnesses (D2189 registry, `tools/d2049-witnesses.tsv`)

Every hypothesis above is met at the CT0 example (`LtbCt0Witness.stK`, `RetWordWitness`): the
step-start `SEE` reset `stK true` to `st0 true` is a `RetFrame` step; the record is `RetBase`
(`retBase_stepInv`), whose per-state facts give each part of `RetStepInv.of_parts`. -/

section witness
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordWitness
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal

/-- A real step: the step-start `SEE` reset from the CT0 example state `stK true` to `st0 true`
(the start state of word 34's `RET X30`, `RetWordWitness.retBase_st0`) is a `RetFrame` step. -/
theorem retFrame_witness : ∃ s t, RetFrame s t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  refine ⟨CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK true, st0 true, ?_, ?_, ?_⟩
  · dsimp only [st0]
  · dsimp only [st0]
    exact IsaWitness.ModelIface.Step.Export.GprsScope.stepReady_See _ (-1) (retBase_stK true).1
  · dsimp only [st0]
    exact RestoreComposeMono.Facts.restore_frame_mono
      (A := [.bInt .SEE]) (by decide)
      (CertiFFI.Card.Rules.Release.Export.CycleKeepsUser.seeSet_restore (-1) _)

/-- `retFrame_bank64`'s hypotheses: a real RET step, a `Bank_BitVec_64` entry off `retFp`. -/
theorem retFrame_bank64_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_BitVec_64, ∀ w ∈ retFp, w.overlaps (.bBitVec_64 k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .MDCR_EL3, by decide⟩

/-- `retFrame_bank32`'s hypotheses: a real RET step, a `Bank_BitVec_32` entry off `retFp`. -/
theorem retFrame_bank32_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_BitVec_32, ∀ w ∈ retFp, w.overlaps (.bBitVec_32 k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .GICC_CTLR, by decide⟩

/-- `retFrame_bank128`'s hypotheses: a real RET step, a `Bank_BitVec_128` entry off `retFp`. -/
theorem retFrame_bank128_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_BitVec_128, ∀ w ∈ retFp, w.overlaps (.bBitVec_128 k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, ._VTTBR_EL2, by decide⟩

/-- `retFrame_bankVB32`'s hypotheses: a real RET step, a `Bank_Vector_Bool_32` entry off `retFp`. -/
theorem retFrame_bankVB32_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_Vector_Bool_32, ∀ w ∈ retFp, w.overlaps (.bVector_Bool_32 k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .SPESampleCounterPending, by decide⟩

/-- `retFrame_bankIntId`'s hypotheses: a real RET step, a `Bank_Option_InterruptID` entry off
`retFp`. -/
theorem retFrame_bankIntId_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_Option_InterruptID, ∀ w ∈ retFp, w.overlaps (.bOption_InterruptID k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .__GIC_Pending, by decide⟩

/-- `retFrame_bankSignal`'s hypotheses: a real RET step, a `Bank_Signal` entry off `retFp`. -/
theorem retFrame_bankSignal_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_Signal, ∀ w ∈ retFp, w.overlaps (.bSignal k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .RTPIDEN, by decide⟩

/-- `retFrame_bankBool`'s hypotheses: a real RET step, a `Bank_Bool` entry off `retFp`. -/
theorem retFrame_bankBool_witness :
    ∃ s t, RetFrame s t ∧
      ∃ k : Bank_Bool, ∀ w ∈ retFp, w.overlaps (.bBool k) = false := by
  obtain ⟨s, t, hf⟩ := retFrame_witness
  exact ⟨s, t, hf, .InGuardedPage, by decide⟩

/-- `RetStepInv.of_parts`'s hypotheses, at the readiness base `RetBase`. -/
theorem retStepInv_of_parts_witness :
    ∃ I : State → Prop, (∀ s t, I s → RetFrame s t → I t) ∧ (∀ s, I s → Debug.Off s) ∧
      (∀ s, I s → Debug.UserCtx s) ∧ (∀ s, I s → EmulatorTerminationOff s.regs) ∧
      (∀ s, I s → EdesrZero s.regs) ∧
      (∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs) ∧
      (∀ s, I s → IsaWitness.Forms.TwoRun.ProfInv s.regs) ∧ (∀ s, I s → BrbeOffR s.regs) ∧
      (∀ s, I s → ImplementationParametersWellFormed s.regs) ∧
      (∀ s, I s → CensusReady s.regs) :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
  ⟨CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetBase, CertiFFI.Card.Rules.Release.TwoRun.RetWord.retBase_stepInv.keep, fun _ h => h.1.off,
    fun _ h => h.1.user, fun _ h => h.1.cycle.emulatorOff, fun _ h => h.1.cycle.edesrZero,
    fun _ h => h.1.btt, fun _ h => h.2.1.1, fun _ h => h.2.1.2.2, fun _ h => h.2.2.1,
    fun _ h => h.2.2.2⟩

/-- `retWord_spairP`'s hypotheses at every `real`: the record `RetBase`, `R := SEE = -1`, the
public set `cyclePubP`, and word 34's `RET X30` (`retX30`). Nothing here depends on `real`. -/
theorem retWord_spairP_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (_er : Event → Event) (I : State → Prop) (P : List Loc) (_pubMem : Nat → Prop)
        (R : State → Prop) (x : Impl.Forms.Branch.RET.data.Fields),
        RetStepInv I ∧ (∀ s, R s → Register.SEE.get s.regs = -1) ∧
        Loc.field .FeatureImpl ∈ P ∧ Loc.field ._PC ∈ P ∧ (∀ l ∈ P, isVlow l = false) ∧
        (∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P) ∧
        (∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P) ∧ (∀ l ∈ speReads, l ∈ P) ∧
        Loc.bBitVec_64 .PMSIDR_EL1 ∈ P ∧ (∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :=
  fun {_} _ _ =>
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
  have j := TwoRun.cyclePubP_joint
  ⟨id, CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetBase, TwoRun.cyclePubP, fun _ => True,
    fun s => Register.SEE.get s.regs = -1, CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWord.retX30,
    CertiFFI.Card.Rules.Release.TwoRun.RetWord.retBase_stepInv, fun _ h => h, by decide, by decide, j.2.2.2.2.2.1,
    fun _ => by decide +revert, by decide, j.2.2.2.2.2.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.2.2.2.2.2,
    j.2.2.1⟩

/-- The readiness base with BRBE absent, a RET closure record (BRBE absent). -/
theorem retBaseF_stepInvF :
    RetStepInvF (fun s => CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetBase s ∧ featureAt s.regs .FEAT_BRBE = false) :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
  ⟨fun s t h hf => ⟨CertiFFI.Card.Rules.Release.TwoRun.RetWord.retBase_stepInv.keep s t h.1 hf,
      (CertiFFI.Card.Rules.Release.TwoRun.RetWord.retFrame_featureAt hf _).trans h.2⟩,
    fun _ h => h.1.1, fun _ h => ⟨h.1.2.1.1, h.1.2.1.2.1, h.2⟩, fun _ h => h.1.2.2.1,
    fun _ h => h.1.2.2.2⟩

/-- `RetStepInvF.of_parts`'s hypotheses, at the readiness base with BRBE absent. -/
theorem retStepInvF_of_parts_witness :
    ∃ I : State → Prop, (∀ s t, I s → RetFrame s t → I t) ∧ (∀ s, I s → Debug.Off s) ∧
      (∀ s, I s → Debug.UserCtx s) ∧ (∀ s, I s → EmulatorTerminationOff s.regs) ∧
      (∀ s, I s → EdesrZero s.regs) ∧
      (∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs) ∧
      (∀ s, I s → IsaWitness.Forms.TwoRun.ProfInv s.regs) ∧
      (∀ s, I s → featureAt s.regs .FEAT_BRBE = false) ∧
      (∀ s, I s → ImplementationParametersWellFormed s.regs) ∧
      (∀ s, I s → CensusReady s.regs) :=
  ⟨_, retBaseF_stepInvF.keep, fun _ h => h.1.1.off, fun _ h => h.1.1.user,
    fun _ h => h.1.1.cycle.emulatorOff, fun _ h => h.1.1.cycle.edesrZero, fun _ h => h.1.1.btt,
    fun _ h => h.1.2.1.1, fun _ h => h.2, fun _ h => h.1.2.2.1, fun _ h => h.1.2.2.2⟩

/-- The CT0 example state meets the BRBE-absent base: `FEAT_BRBE = false` is its chip premise
(`CycleInterruptEntryConfig`), not a register choice. -/
theorem retBaseF_stK (k : Bool) :
    CertiFFI.Card.Rules.Release.TwoRun.RetWord.RetBase (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK k) ∧
      featureAt (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK k).regs .FEAT_BRBE = false :=
  ⟨retBase_stK k, (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.chip k).intCfg.1.2.2.2.2.2.2.1⟩

/-- `retWord_spairPF`'s hypotheses at every `real`: the BRBE-absent base, `R := SEE = -1`,
`cyclePubP`, `retX`. -/
theorem retWord_spairPF_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      ∃ (_er : Event → Event) (I : State → Prop) (P : List Loc) (_pubMem : Nat → Prop)
        (R : State → Prop) (x : Impl.Forms.Branch.RET.data.Fields),
        RetStepInvF I ∧ (∀ s, R s → Register.SEE.get s.regs = -1) ∧
        Loc.field .FeatureImpl ∈ P ∧ Loc.field ._PC ∈ P ∧ (∀ l ∈ P, isVlow l = false) ∧
        (∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P) ∧
        (∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P) ∧ (∀ l ∈ speReads, l ∈ P) ∧
        Loc.bBitVec_64 .PMSIDR_EL1 ∈ P ∧ (∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :=
  fun {_} _ _ =>
  have j := TwoRun.cyclePubP_joint
  ⟨id, _, TwoRun.cyclePubP, fun _ => True,
    fun s => Register.SEE.get s.regs = -1, CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWord.retX30,
    retBaseF_stepInvF, fun _ h => h, by decide, by decide, j.2.2.2.2.2.1,
    fun _ => by decide +revert, by decide, j.2.2.2.2.2.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.2.2.2.2.2,
    j.2.2.1⟩

end witness

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
