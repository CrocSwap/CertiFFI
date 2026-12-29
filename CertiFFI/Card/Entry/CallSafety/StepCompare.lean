/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCompare
public import CertiFFI.Card.Entry.CallSafety.SimdMoves

/-! One recorded step for each vector comparison of whole numbers, and for UMAX, UMIN, SMAX, SMIN, UMAXV and UMINV. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Simd (KeepsControls vectorRun writeMem)
open IsaWitness.Forms.Impl.Forms.VectorLogical
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
attribute [local instance] IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Release.Export.TwoRunCompare
variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

/-- For a vector instruction that writes one register. The value is computed
from the snapshot before the write, even when a source is the destination. -/
theorem stepCompareResult (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) {form : Form} (D : FormData form)
    (data : IsaWitness.Forms.Export.Inventory.fullData form = some D)
    (cf : classifyForm w = some form) (f : D.Fields) (enc : D.encode f = w)
    (see : Int) (ks sites : List Nat) (rd : BitVec 5) {n : Nat} (value : Regs → BitVec n)
    (shape : ∀ c ∈ D.cases, IsaWitness.Release.Export.SvebM1b.BtiShape see ks
      (IsaWitness.Forms.Impl.VectorResult.prog sites rd.toFin value) (c.prog Rat f))
    (d : BitVec 128)
    (eq : ∀ s a u, TransferSite s₀ x s a u pc w see → (value u.regs).zeroExtend 128 = d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x rd d)) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr D data cf f enc _ _ _ shape rfl ?_
  intro s a u site
  have done := site.result (E := E) sites rd value
  have same : withLoad x rd (value u.regs) = withLoad x rd d := by
    unfold withLoad
    rw [eq s a u site, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  rwa [same] at done

theorem stepCmeqReg (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmeqReg.Fields) (cf : classifyForm w = some CmeqReg.form)
    (enc : CmeqReg.encode f = w) (valid : (CmeqReg.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmeqRegV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmeqReg.data rfl cf f enc
    CmeqReg.form.seeIndex (CmeqReg.decodeSites f) [4043,4044,4045,4046] f.rd (bitwiseValue l false f.rn.toFin f.rm.toFin) ?_ _ ?_
  · rw [← cmeqReg_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmeqRegV_value u f ok, site.vec]

theorem stepCmeqZero (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmeqZero.Fields) (cf : classifyForm w = some CmeqZero.form)
    (enc : CmeqZero.encode f = w) (valid : (CmeqZero.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmeqZeroV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmeqZero.data rfl cf f enc
    CmeqZero.form.seeIndex (CmeqZero.decodeSites f) [4032,4033,4034] f.rd (zeroValue l .CompareOp_EQ f.rn.toFin) ?_ _ ?_
  · rw [← cmeqZero_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmeqZeroV_value u f ok, site.vec]

theorem stepCmhi (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Cmhi.Fields) (cf : classifyForm w = some Cmhi.form)
    (enc : Cmhi.encode f = w) (valid : (Cmhi.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmhiV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x Cmhi.data rfl cf f enc
    Cmhi.form.seeIndex (Cmhi.decodeSites f) [4047,4048,4049,4050] f.rd (orderedValue l false true f.rn.toFin f.rm.toFin) ?_ _ ?_
  · rw [← cmhi_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmhiV_value u f ok, site.vec]

theorem stepCmhs (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Cmhs.Fields) (cf : classifyForm w = some Cmhs.form)
    (enc : Cmhs.encode f = w) (valid : (Cmhs.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmhsV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x Cmhs.data rfl cf f enc
    Cmhs.form.seeIndex (Cmhs.decodeSites f) [4047,4048,4049,4050] f.rd (orderedValue l true true f.rn.toFin f.rm.toFin) ?_ _ ?_
  · rw [← cmhs_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmhsV_value u f ok, site.vec]

theorem stepCmgtReg (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmgtReg.Fields) (cf : classifyForm w = some CmgtReg.form)
    (enc : CmgtReg.encode f = w) (valid : (CmgtReg.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmgtRegV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmgtReg.data rfl cf f enc
    CmgtReg.form.seeIndex (CmgtReg.decodeSites f) [4047,4048,4049,4050] f.rd (CmgtReg.result f) ?_ _ ?_
  · rw [← cmgtReg_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmgtRegV_value u f ok, site.vec]

theorem stepCmgeReg (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmgeReg.Fields) (cf : classifyForm w = some CmgeReg.form)
    (enc : CmgeReg.encode f = w) (valid : (CmgeReg.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmgeRegV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmgeReg.data rfl cf f enc
    CmgeReg.form.seeIndex (CmgeReg.decodeSites f) [4047,4048,4049,4050] f.rd (CmgeReg.result f) ?_ _ ?_
  · rw [← cmgeReg_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmgeRegV_value u f ok, site.vec]

theorem stepCmgtZero (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmgtZero.Fields) (cf : classifyForm w = some CmgtZero.form)
    (enc : CmgtZero.encode f = w) (valid : (CmgtZero.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmgtZeroV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmgtZero.data rfl cf f enc
    CmgtZero.form.seeIndex (CmgtZero.decodeSites f) [4032,4033,4034] f.rd (CmgtZero.result f) ?_ _ ?_
  · rw [← cmgtZero_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmgtZeroV_value u f ok, site.vec]

theorem stepCmgeZero (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmgeZero.Fields) (cf : classifyForm w = some CmgeZero.form)
    (enc : CmgeZero.encode f = w) (valid : (CmgeZero.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmgeZeroV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmgeZero.data rfl cf f enc
    CmgeZero.form.seeIndex (CmgeZero.decodeSites f) [4032,4033,4034] f.rd (zeroValue l .CompareOp_GE f.rn.toFin) ?_ _ ?_
  · rw [← cmgeZero_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmgeZeroV_value u f ok, site.vec]

theorem stepCmtst (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Cmtst.Fields) (cf : classifyForm w = some Cmtst.form)
    (enc : Cmtst.encode f = w) (valid : (Cmtst.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmtstV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x Cmtst.data rfl cf f enc
    Cmtst.form.seeIndex (Cmtst.decodeSites f) [4043,4044,4045,4046] f.rd (Cmtst.result f) ?_ _ ?_
  · rw [← cmtst_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmtstV_value u f ok, site.vec]

theorem stepCmltZero (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmltZero.Fields) (cf : classifyForm w = some CmltZero.form)
    (enc : CmltZero.encode f = w) (valid : (CmltZero.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmltZeroV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmltZero.data rfl cf f enc
    CmltZero.form.seeIndex (CmltZero.decodeSites f) [4051,4052,4053] f.rd (zeroValue l .CompareOp_LT f.rn.toFin) ?_ _ ?_
  · rw [← cmltZero_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmltZeroV_value u f ok, site.vec]

theorem stepCmleZero (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmleZero.Fields) (cf : classifyForm w = some CmleZero.form)
    (enc : CmleZero.encode f = w) (valid : (CmleZero.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmleZeroV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmleZero.data rfl cf f enc
    CmleZero.form.seeIndex (CmleZero.decodeSites f) [4032,4033,4034] f.rd (CmleZero.result f) ?_ _ ?_
  · rw [← cmleZero_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmleZeroV_value u f ok, site.vec]

theorem stepUmaxVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UmaxVector.Fields) (cf : classifyForm w = some UmaxVector.form)
    (enc : UmaxVector.encode f = w) (valid : (UmaxVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (umaxVectorV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x UmaxVector.data rfl cf f enc
    UmaxVector.form.seeIndex [] [4821,4822,4823,4824] f.rd (Extrema.value (.vector l) false true f.rn.toFin f.rm.toFin) ?_ _ ?_
  · rw [← umaxVector_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [umaxVectorV_value u f ok, site.vec]

theorem stepUminVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UminVector.Fields) (cf : classifyForm w = some UminVector.form)
    (enc : UminVector.encode f = w) (valid : (UminVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (uminVectorV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x UminVector.data rfl cf f enc
    UminVector.form.seeIndex [] [4821,4822,4823,4824] f.rd (Extrema.value (.vector l) true true f.rn.toFin f.rm.toFin) ?_ _ ?_
  · rw [← uminVector_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [uminVectorV_value u f ok, site.vec]

theorem stepSmaxVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SmaxVector.Fields) (cf : classifyForm w = some SmaxVector.form)
    (enc : SmaxVector.encode f = w) (valid : (SmaxVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (smaxVectorV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x SmaxVector.data rfl cf f enc
    SmaxVector.form.seeIndex [] [4821,4822,4823,4824] f.rd (Extrema.value (.vector l) false false f.rn.toFin f.rm.toFin) ?_ _ ?_
  · rw [← smaxVector_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [smaxVectorV_value u f ok, site.vec]

theorem stepSminVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SminVector.Fields) (cf : classifyForm w = some SminVector.form)
    (enc : SminVector.encode f = w) (valid : (SminVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (sminVectorV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x SminVector.data rfl cf f enc
    SminVector.form.seeIndex [] [4821,4822,4823,4824] f.rd (Extrema.value (.vector l) true false f.rn.toFin f.rm.toFin) ?_ _ ?_
  · rw [← sminVector_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [sminVectorV_value u f ok, site.vec]

theorem stepUmaxv (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Umaxv.Fields) (cf : classifyForm w = some Umaxv.form)
    (enc : Umaxv.encode f = w) (valid : (Umaxv.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (umaxvV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x Umaxv.data rfl cf f enc
    Umaxv.form.seeIndex [] [4829] f.rd (extremumValue l false true f.rn.toFin) ?_ _ ?_
  · rw [← umaxv_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [umaxvV_value u f ok, site.vec]

theorem stepUminv (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Uminv.Fields) (cf : classifyForm w = some Uminv.form)
    (enc : Uminv.encode f = w) (valid : (Uminv.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (uminvV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x Uminv.data rfl cf f enc
    Uminv.form.seeIndex [] [4829] f.rd (extremumValue l true true f.rn.toFin) ?_ _ ?_
  · rw [← uminv_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [uminvV_value u f ok, site.vec]

theorem stepCmeqRegScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmeqRegScalar.Fields) (cf : classifyForm w = some CmeqRegScalar.form)
    (enc : CmeqRegScalar.encode f = w) (valid : (CmeqRegScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmeqRegScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmeqRegScalar.data rfl cf f enc
    CmeqRegScalar.form.seeIndex (CmeqRegScalar.decodeSites f) [4043,4044,4045,4046] f.rd (CmeqRegScalar.result f) ?_ _ ?_
  · rw [← cmeqRegScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmeqRegScalarV_value u f ok, site.vec]

theorem stepCmeqZeroScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmeqZeroScalar.Fields) (cf : classifyForm w = some CmeqZeroScalar.form)
    (enc : CmeqZeroScalar.encode f = w) (valid : (CmeqZeroScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmeqZeroScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmeqZeroScalar.data rfl cf f enc
    CmeqZeroScalar.form.seeIndex (CmeqZeroScalar.decodeSites f) [4032,4033,4034] f.rd (CmeqZeroScalar.result f) ?_ _ ?_
  · rw [← cmeqZeroScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmeqZeroScalarV_value u f ok, site.vec]

theorem stepCmhiScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmhiScalar.Fields) (cf : classifyForm w = some CmhiScalar.form)
    (enc : CmhiScalar.encode f = w) (valid : (CmhiScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmhiScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmhiScalar.data rfl cf f enc
    CmhiScalar.form.seeIndex (CmhiScalar.decodeSites f) [4047,4048,4049,4050] f.rd (CmhiScalar.result f) ?_ _ ?_
  · rw [← cmhiScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmhiScalarV_value u f ok, site.vec]

theorem stepCmhsScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmhsScalar.Fields) (cf : classifyForm w = some CmhsScalar.form)
    (enc : CmhsScalar.encode f = w) (valid : (CmhsScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmhsScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmhsScalar.data rfl cf f enc
    CmhsScalar.form.seeIndex (CmhsScalar.decodeSites f) [4047,4048,4049,4050] f.rd (CmhsScalar.result f) ?_ _ ?_
  · rw [← cmhsScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmhsScalarV_value u f ok, site.vec]

theorem stepCmgtRegScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmgtRegScalar.Fields) (cf : classifyForm w = some CmgtRegScalar.form)
    (enc : CmgtRegScalar.encode f = w) (valid : (CmgtRegScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmgtRegScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmgtRegScalar.data rfl cf f enc
    CmgtRegScalar.form.seeIndex (CmgtRegScalar.decodeSites f) [4047,4048,4049,4050] f.rd (CmgtRegScalar.result f) ?_ _ ?_
  · rw [← cmgtRegScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmgtRegScalarV_value u f ok, site.vec]

theorem stepCmgeRegScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmgeRegScalar.Fields) (cf : classifyForm w = some CmgeRegScalar.form)
    (enc : CmgeRegScalar.encode f = w) (valid : (CmgeRegScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmgeRegScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmgeRegScalar.data rfl cf f enc
    CmgeRegScalar.form.seeIndex (CmgeRegScalar.decodeSites f) [4047,4048,4049,4050] f.rd (CmgeRegScalar.result f) ?_ _ ?_
  · rw [← cmgeRegScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmgeRegScalarV_value u f ok, site.vec]

theorem stepCmgtZeroScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmgtZeroScalar.Fields) (cf : classifyForm w = some CmgtZeroScalar.form)
    (enc : CmgtZeroScalar.encode f = w) (valid : (CmgtZeroScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmgtZeroScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmgtZeroScalar.data rfl cf f enc
    CmgtZeroScalar.form.seeIndex (CmgtZeroScalar.decodeSites f) [4032,4033,4034] f.rd (CmgtZeroScalar.result f) ?_ _ ?_
  · rw [← cmgtZeroScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmgtZeroScalarV_value u f ok, site.vec]

theorem stepCmgeZeroScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmgeZeroScalar.Fields) (cf : classifyForm w = some CmgeZeroScalar.form)
    (enc : CmgeZeroScalar.encode f = w) (valid : (f.size == 3#2) = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmgeZeroScalarV x.v f))) := by
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmgeZeroScalar.data rfl cf f enc
    CmgeZeroScalar.form.seeIndex (CmgeZeroScalar.decodeSites f) [4032,4033,4034] f.rd (zeroShapeValue .scalar .CompareOp_GE f.rn.toFin) ?_ _ ?_
  · rw [← cmgeZeroScalar_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmgeZeroScalarV_value u f, site.vec]

theorem stepCmtstScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmtstScalar.Fields) (cf : classifyForm w = some CmtstScalar.form)
    (enc : CmtstScalar.encode f = w) (valid : (CmtstScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmtstScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmtstScalar.data rfl cf f enc
    CmtstScalar.form.seeIndex (CmtstScalar.decodeSites f) [4043,4044,4045,4046] f.rd (CmtstScalar.result f) ?_ _ ?_
  · rw [← cmtstScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmtstScalarV_value u f ok, site.vec]

theorem stepCmltZeroScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmltZeroScalar.Fields) (cf : classifyForm w = some CmltZeroScalar.form)
    (enc : CmltZeroScalar.encode f = w) (valid : (CmltZeroScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmltZeroScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmltZeroScalar.data rfl cf f enc
    CmltZeroScalar.form.seeIndex (CmltZeroScalar.decodeSites f) [4051,4052,4053] f.rd (CmltZeroScalar.result f) ?_ _ ?_
  · rw [← cmltZeroScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmltZeroScalarV_value u f ok, site.vec]

theorem stepCmleZeroScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : CmleZeroScalar.Fields) (cf : classifyForm w = some CmleZeroScalar.form)
    (enc : CmleZeroScalar.encode f = w) (valid : (CmleZeroScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cmleZeroScalarV x.v f))) := by
  obtain ⟨l, ok⟩ := Option.isSome_iff_exists.mp valid
  refine stepCompareResult good det mem nextMem hw nr hnext hc x CmleZeroScalar.data rfl cf f enc
    CmleZeroScalar.form.seeIndex (CmleZeroScalar.decodeSites f) [4032,4033,4034] f.rd (CmleZeroScalar.result f) ?_ _ ?_
  · rw [← cmleZeroScalar_program f ok]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cmleZeroScalarV_value u f ok, site.vec]

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Release.Export.TwoRunCompare
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem cmeqReg (f : CmeqReg.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmeqReg.encode f = w) (cf : classifyForm w = some CmeqReg.form)
    (valid : (CmeqReg.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmeqRegV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmeqReg (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmeqZero (f : CmeqZero.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmeqZero.encode f = w) (cf : classifyForm w = some CmeqZero.form)
    (valid : (CmeqZero.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmeqZeroV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmeqZero (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmhi (f : Cmhi.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Cmhi.encode f = w) (cf : classifyForm w = some Cmhi.form)
    (valid : (Cmhi.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmhiV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmhi (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmhs (f : Cmhs.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Cmhs.encode f = w) (cf : classifyForm w = some Cmhs.form)
    (valid : (Cmhs.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmhsV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmhs (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmgtReg (f : CmgtReg.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmgtReg.encode f = w) (cf : classifyForm w = some CmgtReg.form)
    (valid : (CmgtReg.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmgtRegV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmgtReg (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmgeReg (f : CmgeReg.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmgeReg.encode f = w) (cf : classifyForm w = some CmgeReg.form)
    (valid : (CmgeReg.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmgeRegV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmgeReg (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmgtZero (f : CmgtZero.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmgtZero.encode f = w) (cf : classifyForm w = some CmgtZero.form)
    (valid : (CmgtZero.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmgtZeroV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmgtZero (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmgeZero (f : CmgeZero.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmgeZero.encode f = w) (cf : classifyForm w = some CmgeZero.form)
    (valid : (CmgeZero.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmgeZeroV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmgeZero (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmtst (f : Cmtst.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Cmtst.encode f = w) (cf : classifyForm w = some Cmtst.form)
    (valid : (Cmtst.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmtstV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmtst (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmltZero (f : CmltZero.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmltZero.encode f = w) (cf : classifyForm w = some CmltZero.form)
    (valid : (CmltZero.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmltZeroV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmltZero (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmleZero (f : CmleZero.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmleZero.encode f = w) (cf : classifyForm w = some CmleZero.form)
    (valid : (CmleZero.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmleZeroV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmleZero (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem umaxVector (f : UmaxVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UmaxVector.encode f = w) (cf : classifyForm w = some UmaxVector.form)
    (valid : (UmaxVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (umaxVectorV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUmaxVector (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem uminVector (f : UminVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UminVector.encode f = w) (cf : classifyForm w = some UminVector.form)
    (valid : (UminVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (uminVectorV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUminVector (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem smaxVector (f : SmaxVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SmaxVector.encode f = w) (cf : classifyForm w = some SmaxVector.form)
    (valid : (SmaxVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (smaxVectorV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSmaxVector (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem sminVector (f : SminVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SminVector.encode f = w) (cf : classifyForm w = some SminVector.form)
    (valid : (SminVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (sminVectorV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSminVector (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem umaxv (f : Umaxv.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Umaxv.encode f = w) (cf : classifyForm w = some Umaxv.form)
    (valid : (Umaxv.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (umaxvV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUmaxv (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem uminv (f : Uminv.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Uminv.encode f = w) (cf : classifyForm w = some Uminv.form)
    (valid : (Uminv.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (uminvV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUminv (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmeqRegScalar (f : CmeqRegScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmeqRegScalar.encode f = w) (cf : classifyForm w = some CmeqRegScalar.form)
    (valid : (CmeqRegScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmeqRegScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmeqRegScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmeqZeroScalar (f : CmeqZeroScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmeqZeroScalar.encode f = w) (cf : classifyForm w = some CmeqZeroScalar.form)
    (valid : (CmeqZeroScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmeqZeroScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmeqZeroScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmhiScalar (f : CmhiScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmhiScalar.encode f = w) (cf : classifyForm w = some CmhiScalar.form)
    (valid : (CmhiScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmhiScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmhiScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmhsScalar (f : CmhsScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmhsScalar.encode f = w) (cf : classifyForm w = some CmhsScalar.form)
    (valid : (CmhsScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmhsScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmhsScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmgtRegScalar (f : CmgtRegScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmgtRegScalar.encode f = w) (cf : classifyForm w = some CmgtRegScalar.form)
    (valid : (CmgtRegScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmgtRegScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmgtRegScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmgeRegScalar (f : CmgeRegScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmgeRegScalar.encode f = w) (cf : classifyForm w = some CmgeRegScalar.form)
    (valid : (CmgeRegScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmgeRegScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmgeRegScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmgtZeroScalar (f : CmgtZeroScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmgtZeroScalar.encode f = w) (cf : classifyForm w = some CmgtZeroScalar.form)
    (valid : (CmgtZeroScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmgtZeroScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmgtZeroScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmgeZeroScalar (f : CmgeZeroScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmgeZeroScalar.encode f = w) (cf : classifyForm w = some CmgeZeroScalar.form)
    (valid : (f.size == 3#2) = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmgeZeroScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmgeZeroScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmtstScalar (f : CmtstScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmtstScalar.encode f = w) (cf : classifyForm w = some CmtstScalar.form)
    (valid : (CmtstScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmtstScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmtstScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmltZeroScalar (f : CmltZeroScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmltZeroScalar.encode f = w) (cf : classifyForm w = some CmltZeroScalar.form)
    (valid : (CmltZeroScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmltZeroScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmltZeroScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem cmleZeroScalar (f : CmleZeroScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : CmleZeroScalar.encode f = w) (cf : classifyForm w = some CmleZeroScalar.form)
    (valid : (CmleZeroScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cmleZeroScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCmleZeroScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
