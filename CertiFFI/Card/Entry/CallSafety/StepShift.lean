/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunShift
public import CertiFFI.Card.Entry.CallSafety.SimdMoves

/-! One recorded step for each vector shift by a constant, and for widening, narrowing and adding with widening. All operands, also an old value of the target
that is kept or added to, are read from the state before the instruction. -/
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
open IsaWitness.Release.Export.TwoRunShift
variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

/-- For a vector instruction that writes one register. The value is computed
from the snapshot before the write, even when a source is the destination. -/
theorem stepShiftResult (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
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

theorem stepShlVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : ShlVector.Fields) (cf : classifyForm w = some ShlVector.form)
    (enc : ShlVector.encode f = w) (valid : (ShlVector.selected f.immh (ShlVector.wide f)).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (shlVectorV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x ShlVector.data rfl cf f enc
    ShlVector.form.seeIndex [] [4799] f.val.rd (shlVectorResult f) ?_ _ ?_
  · rw [← shlVector_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [shlVectorV_value, site.vec]

theorem stepUshrVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UshrVector.Fields) (cf : classifyForm w = some UshrVector.form)
    (enc : UshrVector.encode f = w) (valid : (UshrVector.selected f.immh f.q).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (ushrVectorV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x UshrVector.data rfl cf f enc
    UshrVector.form.seeIndex [] [4980, 4981] f.val.rd (UshrVector.result f) ?_ _ ?_
  · rw [← ushrVector_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [ushrVectorV_value, site.vec]

theorem stepSshrVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SshrVector.Fields) (cf : classifyForm w = some SshrVector.form)
    (enc : SshrVector.encode f = w) (valid : (SshrVector.selected f.immh f.q).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (sshrVectorV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x SshrVector.data rfl cf f enc
    SshrVector.form.seeIndex [] [4980, 4981] f.val.rd (SshrVector.result f) ?_ _ ?_
  · rw [← sshrVector_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [sshrVectorV_value, site.vec]

theorem stepUshll (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Ushll.Fields) (cf : classifyForm w = some Ushll.form)
    (enc : Ushll.encode f = w) (valid : (Ushll.selected f.immh).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (ushllV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x Ushll.data rfl cf f enc
    Ushll.form.seeIndex [] [4982, 4983] f.val.rd (ushllResult f) ?_ _ ?_
  · rw [← ushll_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [ushllV_value, site.vec]

theorem stepSshll (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Sshll.Fields) (cf : classifyForm w = some Sshll.form)
    (enc : Sshll.encode f = w) (valid : (Sshll.selected f.immh).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (sshllV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x Sshll.data rfl cf f enc
    Sshll.form.seeIndex [] [4982, 4983] f.val.rd (sshllResult f) ?_ _ ?_
  · rw [← sshll_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [sshllV_value, site.vec]

theorem stepXtn (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Xtn.Fields) (cf : classifyForm w = some Xtn.form)
    (enc : Xtn.encode f = w) (valid : (Xtn.selected f.size).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (xtnV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x Xtn.data rfl cf f enc
    Xtn.form.seeIndex [] [5030, 5031] f.rd (xtnResult f) ?_ _ ?_
  · rw [← xtn_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [xtnV_value, site.vec]

theorem stepShrn (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Shrn.Fields) (cf : classifyForm w = some Shrn.form)
    (enc : Shrn.encode f = w) (valid : (Shrn.selected f.immh).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (shrnV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x Shrn.data rfl cf f enc
    Shrn.form.seeIndex [] [4740, 4741] f.val.rd (shrnResult f) ?_ _ ?_
  · rw [← shrn_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [shrnV_value, site.vec]

theorem stepUsraVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UsraVector.Fields) (cf : classifyForm w = some UsraVector.form)
    (enc : UsraVector.encode f = w) (valid : (UsraVector.selected f.immh f.q).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (usraVectorV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x UsraVector.data rfl cf f enc
    UsraVector.form.seeIndex [] [4980, 4981] f.val.rd (UsraVector.result f) ?_ _ ?_
  · rw [← usraVector_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [usraVectorV_value, site.vec]

theorem stepSsraVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SsraVector.Fields) (cf : classifyForm w = some SsraVector.form)
    (enc : SsraVector.encode f = w) (valid : (SsraVector.selected f.immh f.q).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (ssraVectorV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x SsraVector.data rfl cf f enc
    SsraVector.form.seeIndex [] [4980, 4981] f.val.rd (SsraVector.result f) ?_ _ ?_
  · rw [← ssraVector_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [ssraVectorV_value, site.vec]

theorem stepUaddl (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Uaddl.Fields) (cf : classifyForm w = some Uaddl.form)
    (enc : Uaddl.encode f = w) (valid : (Uaddl.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (uaddlV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x Uaddl.data rfl cf f enc
    Uaddl.form.seeIndex [] [4752, 4753, 4754, 4755] f.rd (uaddlResult f) ?_ _ ?_
  · rw [← uaddl_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [uaddlV_value, site.vec]

theorem stepUaddw (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Uaddw.Fields) (cf : classifyForm w = some Uaddw.form)
    (enc : Uaddw.encode f = w) (valid : (Uaddw.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (uaddwV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x Uaddw.data rfl cf f enc
    Uaddw.form.seeIndex [] [4756, 4757, 4758, 4759] f.rd (uaddwResult f) ?_ _ ?_
  · rw [← uaddw_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [uaddwV_value, site.vec]

theorem stepSaddl (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Saddl.Fields) (cf : classifyForm w = some Saddl.form)
    (enc : Saddl.encode f = w) (valid : (Saddl.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (saddlV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x Saddl.data rfl cf f enc
    Saddl.form.seeIndex [] [4752, 4753, 4754, 4755] f.rd (saddlResult f) ?_ _ ?_
  · rw [← saddl_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [saddlV_value, site.vec]

theorem stepSaddw (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Saddw.Fields) (cf : classifyForm w = some Saddw.form)
    (enc : Saddw.encode f = w) (valid : (Saddw.selected f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (saddwV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x Saddw.data rfl cf f enc
    Saddw.form.seeIndex [] [4756, 4757, 4758, 4759] f.rd (saddwResult f) ?_ _ ?_
  · rw [← saddw_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [saddwV_value, site.vec]

theorem stepShlScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : ShlScalar.Fields) (cf : classifyForm w = some ShlScalar.form)
    (enc : ShlScalar.encode f = w) (valid : (ShlScalar.selected f.immh).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (shlScalarV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x ShlScalar.data rfl cf f enc
    ShlScalar.form.seeIndex [] [4799] f.rd (ShlScalar.result f) ?_ _ ?_
  · rw [← shlScalar_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [shlScalarV_value, site.vec]

theorem stepUshrScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UshrScalar.Fields) (cf : classifyForm w = some UshrScalar.form)
    (enc : UshrScalar.encode f = w) (valid : (UshrScalar.selected f.immh).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (ushrScalarV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x UshrScalar.data rfl cf f enc
    UshrScalar.form.seeIndex [] [4980, 4981] f.rd (UshrScalar.result f) ?_ _ ?_
  · rw [← ushrScalar_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [ushrScalarV_value, site.vec]

theorem stepSshrScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SshrScalar.Fields) (cf : classifyForm w = some SshrScalar.form)
    (enc : SshrScalar.encode f = w) (valid : (SshrScalar.selected f.immh).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (sshrScalarV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x SshrScalar.data rfl cf f enc
    SshrScalar.form.seeIndex [] [4980, 4981] f.rd (SshrScalar.result f) ?_ _ ?_
  · rw [← sshrScalar_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [sshrScalarV_value, site.vec]

theorem stepUsraScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : UsraScalar.Fields) (cf : classifyForm w = some UsraScalar.form)
    (enc : UsraScalar.encode f = w) (valid : (UsraScalar.selected f.immh).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (usraScalarV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x UsraScalar.data rfl cf f enc
    UsraScalar.form.seeIndex [] [4980, 4981] f.rd (UsraScalar.result f) ?_ _ ?_
  · rw [← usraScalar_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [usraScalarV_value, site.vec]

theorem stepSsraScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SsraScalar.Fields) (cf : classifyForm w = some SsraScalar.form)
    (enc : SsraScalar.encode f = w) (valid : (SsraScalar.selected f.immh).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (ssraScalarV x.v f))) := by
  refine stepShiftResult good det mem nextMem hw nr hnext hc x SsraScalar.data rfl cf f enc
    SsraScalar.form.seeIndex [] [4980, 4981] f.rd (SsraScalar.result f) ?_ _ ?_
  · rw [← ssraScalar_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [ssraScalarV_value, site.vec]

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Release.Export.TwoRunShift
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem shlVector (f : ShlVector.Raw.Fields) (apart : ShlVector.Raw.encode f &&& 3220765696#32 ≠ 251679744#32)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : ShlVector.Raw.encode f = w) (cf : classifyForm w = some ShlVector.form)
    (valid : (ShlVector.selected f.immh (ShlVector.wide ⟨f, apart⟩)).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (shlVectorV x.v ⟨f, apart⟩))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepShlVector (s₀ := s) h.good h.det h.code after c n h.step k x ⟨f, apart⟩ cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem ushrVector (f : UshrVector.Raw.Fields) (apart : UshrVector.Raw.encode f &&& 3220765696#32 ≠ 788530176#32)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UshrVector.Raw.encode f = w) (cf : classifyForm w = some UshrVector.form)
    (valid : (UshrVector.selected f.immh f.q).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (ushrVectorV x.v ⟨f, apart⟩))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUshrVector (s₀ := s) h.good h.det h.code after c n h.step k x ⟨f, apart⟩ cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem sshrVector (f : SshrVector.Raw.Fields) (apart : SshrVector.Raw.encode f &&& 3220765696#32 ≠ 251659264#32)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SshrVector.Raw.encode f = w) (cf : classifyForm w = some SshrVector.form)
    (valid : (SshrVector.selected f.immh f.q).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (sshrVectorV x.v ⟨f, apart⟩))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSshrVector (s₀ := s) h.good h.det h.code after c n h.step k x ⟨f, apart⟩ cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem ushll (f : Ushll.Raw.Fields) (apart : Ushll.Raw.encode f &&& 3220765696#32 ≠ 788571136#32)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Ushll.Raw.encode f = w) (cf : classifyForm w = some Ushll.form)
    (valid : (Ushll.selected f.immh).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (ushllV x.v ⟨f, apart⟩))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUshll (s₀ := s) h.good h.det h.code after c n h.step k x ⟨f, apart⟩ cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem sshll (f : Sshll.Raw.Fields) (apart : Sshll.Raw.encode f &&& 3220765696#32 ≠ 251700224#32)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Sshll.Raw.encode f = w) (cf : classifyForm w = some Sshll.form)
    (valid : (Sshll.selected f.immh).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (sshllV x.v ⟨f, apart⟩))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSshll (s₀ := s) h.good h.det h.code after c n h.step k x ⟨f, apart⟩ cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem xtn (f : Xtn.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Xtn.encode f = w) (cf : classifyForm w = some Xtn.form)
    (valid : (Xtn.selected f.size).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (xtnV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepXtn (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem shrn (f : Shrn.Raw.Fields) (apart : Shrn.Raw.encode f &&& 3220765696#32 ≠ 251692032#32)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Shrn.Raw.encode f = w) (cf : classifyForm w = some Shrn.form)
    (valid : (Shrn.selected f.immh).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (shrnV x.v ⟨f, apart⟩))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepShrn (s₀ := s) h.good h.det h.code after c n h.step k x ⟨f, apart⟩ cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem usraVector (f : UsraVector.Raw.Fields) (apart : UsraVector.Raw.encode f &&& 3220765696#32 ≠ 788534272#32)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UsraVector.Raw.encode f = w) (cf : classifyForm w = some UsraVector.form)
    (valid : (UsraVector.selected f.immh f.q).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (usraVectorV x.v ⟨f, apart⟩))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUsraVector (s₀ := s) h.good h.det h.code after c n h.step k x ⟨f, apart⟩ cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem ssraVector (f : SsraVector.Raw.Fields) (apart : SsraVector.Raw.encode f &&& 3220765696#32 ≠ 251663360#32)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SsraVector.Raw.encode f = w) (cf : classifyForm w = some SsraVector.form)
    (valid : (SsraVector.selected f.immh f.q).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (ssraVectorV x.v ⟨f, apart⟩))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSsraVector (s₀ := s) h.good h.det h.code after c n h.step k x ⟨f, apart⟩ cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem uaddl (f : Uaddl.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Uaddl.encode f = w) (cf : classifyForm w = some Uaddl.form)
    (valid : (Uaddl.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (uaddlV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUaddl (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem uaddw (f : Uaddw.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Uaddw.encode f = w) (cf : classifyForm w = some Uaddw.form)
    (valid : (Uaddw.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (uaddwV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUaddw (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem saddl (f : Saddl.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Saddl.encode f = w) (cf : classifyForm w = some Saddl.form)
    (valid : (Saddl.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (saddlV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSaddl (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem saddw (f : Saddw.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Saddw.encode f = w) (cf : classifyForm w = some Saddw.form)
    (valid : (Saddw.selected f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (saddwV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSaddw (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem shlScalar (f : ShlScalar.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : ShlScalar.encode f = w) (cf : classifyForm w = some ShlScalar.form)
    (valid : (ShlScalar.selected f.immh).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (shlScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepShlScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem ushrScalar (f : UshrScalar.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UshrScalar.encode f = w) (cf : classifyForm w = some UshrScalar.form)
    (valid : (UshrScalar.selected f.immh).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (ushrScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUshrScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem sshrScalar (f : SshrScalar.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SshrScalar.encode f = w) (cf : classifyForm w = some SshrScalar.form)
    (valid : (SshrScalar.selected f.immh).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (sshrScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSshrScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem usraScalar (f : UsraScalar.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : UsraScalar.encode f = w) (cf : classifyForm w = some UsraScalar.form)
    (valid : (UsraScalar.selected f.immh).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (usraScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUsraScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem ssraScalar (f : SsraScalar.Fields)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SsraScalar.encode f = w) (cf : classifyForm w = some SsraScalar.form)
    (valid : (SsraScalar.selected f.immh).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (ssraScalarV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSsraScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
