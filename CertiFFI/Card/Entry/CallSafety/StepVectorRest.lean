/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StepArith
public import IsaWitness.Release.Export.TwoRunVectorRest

/-! The steps of the 31 vector instructions in TwoRunVectorRest.lean. Each reads the registers as they were before it, also the one that it writes. -/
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
open IsaWitness.Release.Export.TwoRunVectorRest
variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

theorem stepCnt (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Cnt.Fields) (cf : classifyForm w = some Cnt.form)
    (enc : Cnt.encode f = w) (valid : (Cnt.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (cntV x.v f))) := by
  refine stepArithResult good det mem nextMem hw nr hnext hc x Cnt.data rfl cf f enc
    Cnt.form.seeIndex [] [4054,4055] f.rd (Cnt.result f) ?_ _ ?_
  · rw [← cnt_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [cntV_value, site.vec]

theorem stepClz (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Clz.Fields) (cf : classifyForm w = some Clz.form)
    (enc : Clz.encode f = w) (valid : (Clz.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (clzV x.v f))) := by
  refine stepArithResult good det mem nextMem hw nr hnext hc x Clz.data rfl cf f enc
    Clz.form.seeIndex [] [4029,4030] f.rd (Clz.result f) ?_ _ ?_
  · rw [← clz_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [clzV_value, site.vec]

theorem stepMulVec (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : MulVector.Fields) (cf : classifyForm w = some MulVector.form)
    (enc : MulVector.encode f = w) (valid : (MulVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (mulVecV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x MulVector.data rfl cf f enc
    MulVector.form.seeIndex [] [4664,4665,4666,4667] f.rd (Multiply.value (Shape.vector l) (MulVector.operation l) (MulVector.src f) (MulVector.right f)) ?_ _ ?_
  · rw [← mulVec_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [mulVecV_value u f valid, site.vec]

theorem stepMla (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : MlaVector.Fields) (cf : classifyForm w = some MlaVector.form)
    (enc : MlaVector.encode f = w) (valid : (MlaVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (mlaV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x MlaVector.data rfl cf f enc
    MlaVector.form.seeIndex [] [4647,4648,4649,4650] f.rd (MultiplyAccumulate.value (Shape.vector l) false (MlaVector.dst f) (MlaVector.src f) (MlaVector.right f)) ?_ _ ?_
  · rw [← mla_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [mlaV_value u f valid, site.vec]

theorem stepMls (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : MlsVector.Fields) (cf : classifyForm w = some MlsVector.form)
    (enc : MlsVector.encode f = w) (valid : (MlsVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (mlsV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x MlsVector.data rfl cf f enc
    MlsVector.form.seeIndex [] [4647,4648,4649,4650] f.rd (MultiplyAccumulate.value (Shape.vector l) true (MlsVector.dst f) (MlsVector.src f) (MlsVector.right f)) ?_ _ ?_
  · rw [← mls_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [mlsV_value u f valid, site.vec]

theorem stepAbsVec (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : AbsVector.Fields) (cf : classifyForm w = some AbsVector.form)
    (enc : AbsVector.encode f = w) (valid : (AbsVector.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (absVecV x.v f))) := by
  refine stepArithResult good det mem nextMem hw nr hnext hc x AbsVector.data rfl cf f enc
    AbsVector.form.seeIndex [] [3911,3912] f.rd (AbsVector.result f) ?_ _ ?_
  · rw [← absVec_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [absVecV_value, site.vec]

theorem stepUshl (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Ushl.Fields) (cf : classifyForm w = some Ushl.form)
    (enc : Ushl.encode f = w) (valid : (Ushl.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (ushlV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Ushl.data rfl cf f enc
    Ushl.form.seeIndex [] [4940,4941] f.rd (UnsignedShift.value l (Ushl.src f) (Ushl.offsets f)) ?_ _ ?_
  · rw [← ushl_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [ushlV_value u f valid, site.vec]

theorem stepSshl (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SshlVector.Fields) (cf : classifyForm w = some SshlVector.form)
    (enc : SshlVector.encode f = w) (valid : (SshlVector.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (sshlV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine memoryTimed good det mem nextMem hw hnext hc nr SshlVector.data rfl cf f enc
    SshlVector.form.seeIndex [] (SaturatingResult.prog (VariableShift.sites l false false false) f.rd.toFin
      (VariableShift.value l false false false (SshlVector.src f) (SshlVector.rhs f))) ?_ rfl ?_
  · rw [← sshl_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [shiftRun _ _ _ _ _ _ ((IsaWitness.Std.Simd.enabled_iff_access u).mp site.enabled)]
    have done := site.result (E := E) (VariableShift.sites l false false false) f.rd
      (fun r => (VariableShift.value l false false false (SshlVector.src f) (SshlVector.rhs f) r).1)
    have same : withLoad x f.rd (VariableShift.value l false false false (SshlVector.src f) (SshlVector.rhs f) u.regs).1 =
        withLoad x f.rd (sshlV x.v f) := by
      unfold withLoad
      rw [sshlV_value u f valid, site.vec, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
    rwa [same] at done

theorem stepUmull (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UmullVector.Fields) (cf : classifyForm w = some UmullVector.form)
    (enc : UmullVector.encode f = w) (valid : (UmullVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (umullV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x UmullVector.data rfl cf f enc
    UmullVector.form.seeIndex [] [4852,4853,4854] f.rd (MultiplyLongVector.value l true (UmullVector.high f) (UmullVector.src f) (UmullVector.right f)) ?_ _ ?_
  · rw [← umull_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [umullV_value u f valid, site.vec]

theorem stepSmull (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SmullVector.Fields) (cf : classifyForm w = some SmullVector.form)
    (enc : SmullVector.encode f = w) (valid : (SmullVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (smullV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x SmullVector.data rfl cf f enc
    SmullVector.form.seeIndex [] [4852,4853,4854] f.rd (MultiplyLongVector.value l false (SmullVector.high f) (SmullVector.src f) (SmullVector.right f)) ?_ _ ?_
  · rw [← smull_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [smullV_value u f valid, site.vec]

theorem stepUmlal (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UmlalVector.Fields) (cf : classifyForm w = some UmlalVector.form)
    (enc : UmlalVector.encode f = w) (valid : (UmlalVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (umlalV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x UmlalVector.data rfl cf f enc
    UmlalVector.form.seeIndex [] [4830,4831,4832,4833,4834] f.rd (MultiplyLongAccumulateVector.value l false true (UmlalVector.high f) (UmlalVector.dst f) (UmlalVector.src f) (UmlalVector.right f)) ?_ _ ?_
  · rw [← umlal_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [umlalV_value u f valid, site.vec]

theorem stepSmlal (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SmlalVector.Fields) (cf : classifyForm w = some SmlalVector.form)
    (enc : SmlalVector.encode f = w) (valid : (SmlalVector.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (smlalV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x SmlalVector.data rfl cf f enc
    SmlalVector.form.seeIndex [] [4830,4831,4832,4833,4834] f.rd (MultiplyLongAccumulateVector.value l false false (SmlalVector.high f) (SmlalVector.dst f) (SmlalVector.src f) (SmlalVector.right f)) ?_ _ ?_
  · rw [← smlal_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [smlalV_value u f valid, site.vec]

theorem stepSmaxv (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Smaxv.Fields) (cf : classifyForm w = some Smaxv.form)
    (enc : Smaxv.encode f = w) (valid : (Smaxv.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (smaxvV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Smaxv.data rfl cf f enc
    Smaxv.form.seeIndex [] [4829] f.rd (extremumValue l false false (Smaxv.src f)) ?_ _ ?_
  · rw [← smaxv_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [smaxvV_value u f valid, site.vec]

theorem stepSminv (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Sminv.Fields) (cf : classifyForm w = some Sminv.form)
    (enc : Sminv.encode f = w) (valid : (Sminv.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (sminvV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Sminv.data rfl cf f enc
    Sminv.form.seeIndex [] [4829] f.rd (extremumValue l true false (Sminv.src f)) ?_ _ ?_
  · rw [← sminv_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [sminvV_value u f valid, site.vec]

theorem stepUmaxp (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Umaxp.Fields) (cf : classifyForm w = some Umaxp.form)
    (enc : Umaxp.encode f = w) (valid : (Umaxp.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (umaxpV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Umaxp.data rfl cf f enc
    Umaxp.form.seeIndex [] [4825,4826,4827,4828] f.rd (MaxPair.pairValue l false true (Umaxp.src f) (Umaxp.srcM f)) ?_ _ ?_
  · rw [← umaxp_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [umaxpV_value u f valid, site.vec]

theorem stepUminp (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Uminp.Fields) (cf : classifyForm w = some Uminp.form)
    (enc : Uminp.encode f = w) (valid : (Uminp.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (uminpV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Uminp.data rfl cf f enc
    Uminp.form.seeIndex [] [4825,4826,4827,4828] f.rd (MaxPair.pairValue l true true (Uminp.src f) (Uminp.srcM f)) ?_ _ ?_
  · rw [← uminp_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [uminpV_value u f valid, site.vec]

theorem stepSmaxp (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Smaxp.Fields) (cf : classifyForm w = some Smaxp.form)
    (enc : Smaxp.encode f = w) (valid : (Smaxp.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (smaxpV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Smaxp.data rfl cf f enc
    Smaxp.form.seeIndex [] [4825,4826,4827,4828] f.rd (MaxPair.pairValue l false false (Smaxp.src f) (Smaxp.srcM f)) ?_ _ ?_
  · rw [← smaxp_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [smaxpV_value u f valid, site.vec]

theorem stepSminp (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Sminp.Fields) (cf : classifyForm w = some Sminp.form)
    (enc : Sminp.encode f = w) (valid : (Sminp.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (sminpV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Sminp.data rfl cf f enc
    Sminp.form.seeIndex [] [4825,4826,4827,4828] f.rd (MaxPair.pairValue l true false (Sminp.src f) (Sminp.srcM f)) ?_ _ ?_
  · rw [← sminp_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [sminpV_value u f valid, site.vec]

theorem stepUaddlv (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Uaddlv.Fields) (cf : classifyForm w = some Uaddlv.form)
    (enc : Uaddlv.encode f = w) (valid : (Uaddlv.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (uaddlvV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Uaddlv.data rfl cf f enc
    Uaddlv.form.seeIndex [] [] f.rd (longReduceValue l true (Uaddlv.src f)) ?_ _ ?_
  · rw [← uaddlv_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [uaddlvV_value u f valid, site.vec]

theorem stepSaddlv (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Saddlv.Fields) (cf : classifyForm w = some Saddlv.form)
    (enc : Saddlv.encode f = w) (valid : (Saddlv.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (saddlvV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Saddlv.data rfl cf f enc
    Saddlv.form.seeIndex [] [] f.rd (longReduceValue l false (Saddlv.src f)) ?_ _ ?_
  · rw [← saddlv_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [saddlvV_value u f valid, site.vec]

theorem stepUaddlp (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Uaddlp.Fields) (cf : classifyForm w = some Uaddlp.form)
    (enc : Uaddlp.encode f = w) (valid : (Uaddlp.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (uaddlpV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Uaddlp.data rfl cf f enc
    Uaddlp.form.seeIndex [] [4748,4749,4750,4751] f.rd (widenPairValue l false true (Uaddlp.dst f) (Uaddlp.src f)) ?_ _ ?_
  · rw [← uaddlp_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [uaddlpV_value u f valid, site.vec]

theorem stepMulElt (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : MulElement.Fields) (cf : classifyForm w = some MulElement.form)
    (enc : MulElement.encode f = w) (valid : (MulElement.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (mulEltV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x MulElement.data rfl cf f enc
    MulElement.form.seeIndex [4671,4672] [4668,4669,4670] f.rd (IndexedMultiply.value (Shape.vector l.layout) l.source (MulElement.src f)) ?_ _ ?_
  · rw [← mulElt_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [mulEltV_value u f valid, site.vec]

theorem stepMlaElt (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : MlaElement.Fields) (cf : classifyForm w = some MlaElement.form)
    (enc : MlaElement.encode f = w) (valid : (MlaElement.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (mlaEltV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x MlaElement.data rfl cf f enc
    MlaElement.form.seeIndex [4654,4655] [4651,4652,4653] f.rd (IndexedMultiplyAccumulate.value (Shape.vector l.layout) l.source false (MlaElement.dst f) (MlaElement.src f)) ?_ _ ?_
  · rw [← mlaElt_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [mlaEltV_value u f valid, site.vec]

theorem stepMlsElt (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : MlsElement.Fields) (cf : classifyForm w = some MlsElement.form)
    (enc : MlsElement.encode f = w) (valid : (MlsElement.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (mlsEltV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x MlsElement.data rfl cf f enc
    MlsElement.form.seeIndex [4656,4657] [4651,4652,4653] f.rd (IndexedMultiplyAccumulate.value (Shape.vector l.layout) l.source true (MlsElement.dst f) (MlsElement.src f)) ?_ _ ?_
  · rw [← mlsElt_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [mlsEltV_value u f valid, site.vec]

theorem stepUmullElt (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UmullElement.Fields) (cf : classifyForm w = some UmullElement.form)
    (enc : UmullElement.encode f = w) (valid : (UmullElement.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (umullEltV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x UmullElement.data rfl cf f enc
    UmullElement.form.seeIndex [4860,4861] (IndexedMultiplyLongForms.draws none) f.rd (IndexedMultiplyLong.value l.layout l.source none true (UmullElement.wide f) (UmullElement.dst f) (UmullElement.src f)) ?_ _ ?_
  · rw [← umullElt_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [umullEltV_value u f valid, site.vec]

theorem stepSmullElt (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SmullElement.Fields) (cf : classifyForm w = some SmullElement.form)
    (enc : SmullElement.encode f = w) (valid : (SmullElement.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (smullEltV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x SmullElement.data rfl cf f enc
    SmullElement.form.seeIndex [4858,4859] (IndexedMultiplyLongForms.draws none) f.rd (IndexedMultiplyLong.value l.layout l.source none false (SmullElement.wide f) (SmullElement.dst f) (SmullElement.src f)) ?_ _ ?_
  · rw [← smullElt_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [smullEltV_value u f valid, site.vec]

theorem stepUmlalElt (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UmlalElement.Fields) (cf : classifyForm w = some UmlalElement.form)
    (enc : UmlalElement.encode f = w) (valid : (UmlalElement.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (umlalEltV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x UmlalElement.data rfl cf f enc
    UmlalElement.form.seeIndex [4842,4843] (IndexedMultiplyLongForms.draws (some false)) f.rd (IndexedMultiplyLong.value l.layout l.source (some false) true (UmlalElement.wide f) (UmlalElement.dst f) (UmlalElement.src f)) ?_ _ ?_
  · rw [← umlalElt_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [umlalEltV_value u f valid, site.vec]

theorem stepSmlalElt (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SmlalElement.Fields) (cf : classifyForm w = some SmlalElement.form)
    (enc : SmlalElement.encode f = w) (valid : (SmlalElement.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (smlalEltV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x SmlalElement.data rfl cf f enc
    SmlalElement.form.seeIndex [4838,4839] (IndexedMultiplyLongForms.draws (some false)) f.rd (IndexedMultiplyLong.value l.layout l.source (some false) false (SmlalElement.wide f) (SmlalElement.dst f) (SmlalElement.src f)) ?_ _ ?_
  · rw [← smlalElt_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [smlalEltV_value u f valid, site.vec]

theorem stepAbsD (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : AbsScalar.Fields) (cf : classifyForm w = some AbsScalar.form)
    (enc : AbsScalar.encode f = w) (valid : (AbsScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (absDV x.v f))) := by
  refine stepArithResult good det mem nextMem hw nr hnext hc x AbsScalar.data rfl cf f enc
    AbsScalar.form.seeIndex [] [3911,3912] f.rd (AbsScalar.result f) ?_ _ ?_
  · rw [← absD_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [absDV_value, site.vec]

theorem stepUshlD (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UshlScalar.Fields) (cf : classifyForm w = some UshlScalar.form)
    (enc : UshlScalar.encode f = w) (valid : (UshlScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (ushlDV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine memoryTimed good det mem nextMem hw hnext hc nr UshlScalar.data rfl cf f enc
    UshlScalar.form.seeIndex [] (SaturatingResult.prog (VariableShift.sites l false false true) f.rd.toFin
      (VariableShift.value l false false true (UshlScalar.src f) (UshlScalar.rhs f))) ?_ rfl ?_
  · rw [← ushlD_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [shiftRun _ _ _ _ _ _ ((IsaWitness.Std.Simd.enabled_iff_access u).mp site.enabled)]
    have done := site.result (E := E) (VariableShift.sites l false false true) f.rd
      (fun r => (VariableShift.value l false false true (UshlScalar.src f) (UshlScalar.rhs f) r).1)
    have same : withLoad x f.rd (VariableShift.value l false false true (UshlScalar.src f) (UshlScalar.rhs f) u.regs).1 =
        withLoad x f.rd (ushlDV x.v f) := by
      unfold withLoad
      rw [ushlDV_value u f valid, site.vec, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
    rwa [same] at done

theorem stepSshlD (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SshlScalar.Fields) (cf : classifyForm w = some SshlScalar.form)
    (enc : SshlScalar.encode f = w) (valid : (SshlScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (sshlDV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine memoryTimed good det mem nextMem hw hnext hc nr SshlScalar.data rfl cf f enc
    SshlScalar.form.seeIndex [] (SaturatingResult.prog (VariableShift.sites l false false false) f.rd.toFin
      (VariableShift.value l false false false (SshlScalar.src f) (SshlScalar.rhs f))) ?_ rfl ?_
  · rw [← sshlD_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [shiftRun _ _ _ _ _ _ ((IsaWitness.Std.Simd.enabled_iff_access u).mp site.enabled)]
    have done := site.result (E := E) (VariableShift.sites l false false false) f.rd
      (fun r => (VariableShift.value l false false false (SshlScalar.src f) (SshlScalar.rhs f) r).1)
    have same : withLoad x f.rd (VariableShift.value l false false false (SshlScalar.src f) (SshlScalar.rhs f) u.regs).1 =
        withLoad x f.rd (sshlDV x.v f) := by
      unfold withLoad
      rw [sshlDV_value u f valid, site.vec, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
    rwa [same] at done

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Release.Export.TwoRunVectorRest
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem cnt (f : Cnt.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Cnt.encode f = w) (cf : classifyForm w = some Cnt.form)
    (valid : (Cnt.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (cntV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepCnt (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem clz (f : Clz.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Clz.encode f = w) (cf : classifyForm w = some Clz.form)
    (valid : (Clz.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (clzV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepClz (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem mulVec (f : MulVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : MulVector.encode f = w) (cf : classifyForm w = some MulVector.form)
    (valid : (MulVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (mulVecV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepMulVec (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem mla (f : MlaVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : MlaVector.encode f = w) (cf : classifyForm w = some MlaVector.form)
    (valid : (MlaVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (mlaV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepMla (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem mls (f : MlsVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : MlsVector.encode f = w) (cf : classifyForm w = some MlsVector.form)
    (valid : (MlsVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (mlsV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepMls (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem absVec (f : AbsVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : AbsVector.encode f = w) (cf : classifyForm w = some AbsVector.form)
    (valid : (AbsVector.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (absVecV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepAbsVec (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem ushl (f : Ushl.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Ushl.encode f = w) (cf : classifyForm w = some Ushl.form)
    (valid : (Ushl.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (ushlV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUshl (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem sshl (f : SshlVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SshlVector.encode f = w) (cf : classifyForm w = some SshlVector.form)
    (valid : (SshlVector.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (sshlV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSshl (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem umull (f : UmullVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UmullVector.encode f = w) (cf : classifyForm w = some UmullVector.form)
    (valid : (UmullVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (umullV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUmull (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem smull (f : SmullVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SmullVector.encode f = w) (cf : classifyForm w = some SmullVector.form)
    (valid : (SmullVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (smullV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSmull (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem umlal (f : UmlalVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UmlalVector.encode f = w) (cf : classifyForm w = some UmlalVector.form)
    (valid : (UmlalVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (umlalV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUmlal (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem smlal (f : SmlalVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SmlalVector.encode f = w) (cf : classifyForm w = some SmlalVector.form)
    (valid : (SmlalVector.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (smlalV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSmlal (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem smaxv (f : Smaxv.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Smaxv.encode f = w) (cf : classifyForm w = some Smaxv.form)
    (valid : (Smaxv.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (smaxvV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSmaxv (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem sminv (f : Sminv.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Sminv.encode f = w) (cf : classifyForm w = some Sminv.form)
    (valid : (Sminv.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (sminvV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSminv (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem umaxp (f : Umaxp.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Umaxp.encode f = w) (cf : classifyForm w = some Umaxp.form)
    (valid : (Umaxp.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (umaxpV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUmaxp (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem uminp (f : Uminp.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Uminp.encode f = w) (cf : classifyForm w = some Uminp.form)
    (valid : (Uminp.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (uminpV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUminp (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem smaxp (f : Smaxp.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Smaxp.encode f = w) (cf : classifyForm w = some Smaxp.form)
    (valid : (Smaxp.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (smaxpV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSmaxp (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem sminp (f : Sminp.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Sminp.encode f = w) (cf : classifyForm w = some Sminp.form)
    (valid : (Sminp.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (sminpV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSminp (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem uaddlv (f : Uaddlv.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Uaddlv.encode f = w) (cf : classifyForm w = some Uaddlv.form)
    (valid : (Uaddlv.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (uaddlvV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUaddlv (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem saddlv (f : Saddlv.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Saddlv.encode f = w) (cf : classifyForm w = some Saddlv.form)
    (valid : (Saddlv.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (saddlvV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSaddlv (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem uaddlp (f : Uaddlp.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Uaddlp.encode f = w) (cf : classifyForm w = some Uaddlp.form)
    (valid : (Uaddlp.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (uaddlpV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUaddlp (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem mulElt (f : MulElement.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : MulElement.encode f = w) (cf : classifyForm w = some MulElement.form)
    (valid : (MulElement.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (mulEltV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepMulElt (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem mlaElt (f : MlaElement.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : MlaElement.encode f = w) (cf : classifyForm w = some MlaElement.form)
    (valid : (MlaElement.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (mlaEltV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepMlaElt (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem mlsElt (f : MlsElement.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : MlsElement.encode f = w) (cf : classifyForm w = some MlsElement.form)
    (valid : (MlsElement.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (mlsEltV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepMlsElt (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem umullElt (f : UmullElement.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UmullElement.encode f = w) (cf : classifyForm w = some UmullElement.form)
    (valid : (UmullElement.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (umullEltV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUmullElt (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem smullElt (f : SmullElement.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SmullElement.encode f = w) (cf : classifyForm w = some SmullElement.form)
    (valid : (SmullElement.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (smullEltV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSmullElt (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem umlalElt (f : UmlalElement.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UmlalElement.encode f = w) (cf : classifyForm w = some UmlalElement.form)
    (valid : (UmlalElement.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (umlalEltV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUmlalElt (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem smlalElt (f : SmlalElement.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SmlalElement.encode f = w) (cf : classifyForm w = some SmlalElement.form)
    (valid : (SmlalElement.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (smlalEltV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSmlalElt (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem absD (f : AbsScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : AbsScalar.encode f = w) (cf : classifyForm w = some AbsScalar.form)
    (valid : (AbsScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (absDV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepAbsD (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem ushlD (f : UshlScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UshlScalar.encode f = w) (cf : classifyForm w = some UshlScalar.form)
    (valid : (UshlScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (ushlDV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUshlD (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem sshlD (f : SshlScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SshlScalar.encode f = w) (cf : classifyForm w = some SshlScalar.form)
    (valid : (SshlScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (sshlDV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSshlD (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
