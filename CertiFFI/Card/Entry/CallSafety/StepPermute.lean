/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdMoves
public import IsaWitness.Release.Export.TwoRunPermute

/-! One recorded step for each EXT, ZIP, UZP, TRN, REV16, REV32, REV64 and TBL. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Simd (KeepsControls)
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

open IsaWitness.Forms.Impl.Forms.VectorPermute
open IsaWitness.Forms.Impl.Forms.VectorArithmetic IsaWitness.Forms.Impl.Forms.VectorTransfer
open IsaWitness.Release.Export.TwoRunSimdSteps
variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

/-- For a vector instruction that writes one register. The value is computed
from the snapshot before the write, even when a source is the destination. -/
theorem stepPermuteResult (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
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

theorem stepExt (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Ext.Fields) (cf : classifyForm w = some Ext.form)
    (enc : Ext.encode f = w) (valid : Ext.inRange f = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (extV x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Ext.data rfl cf f enc
    Ext.form.seeIndex [] [] f.rd (Ext.value f) ?_ _ ?_
  · rw [← ext_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [extV_value, site.vec]

theorem stepZip1 (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Zip1.Fields) (cf : classifyForm w = some Zip1.form)
    (enc : Zip1.encode f = w) (valid : (Zip1.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (zip1V x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Zip1.data rfl cf f enc
    Zip1.form.seeIndex [] (Zip1.sites f) f.rd (Zip1.result f) ?_ _ ?_
  · rw [← zip1_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [zip1V_value, site.vec]

theorem stepZip2 (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Zip2.Fields) (cf : classifyForm w = some Zip2.form)
    (enc : Zip2.encode f = w) (valid : (Zip2.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (zip2V x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Zip2.data rfl cf f enc
    Zip2.form.seeIndex [] (Zip2.sites f) f.rd (Zip2.result f) ?_ _ ?_
  · rw [← zip2_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [zip2V_value, site.vec]

theorem stepUzp1 (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Uzp1.Fields) (cf : classifyForm w = some Uzp1.form)
    (enc : Uzp1.encode f = w) (valid : (Uzp1.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (uzp1V x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Uzp1.data rfl cf f enc
    Uzp1.form.seeIndex [] (Uzp1.sites f) f.rd (Uzp1.result f) ?_ _ ?_
  · rw [← uzp1_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [uzp1V_value, site.vec]

theorem stepUzp2 (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Uzp2.Fields) (cf : classifyForm w = some Uzp2.form)
    (enc : Uzp2.encode f = w) (valid : (Uzp2.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (uzp2V x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Uzp2.data rfl cf f enc
    Uzp2.form.seeIndex [] (Uzp2.sites f) f.rd (Uzp2.result f) ?_ _ ?_
  · rw [← uzp2_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [uzp2V_value, site.vec]

theorem stepTrn1 (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Trn1.Fields) (cf : classifyForm w = some Trn1.form)
    (enc : Trn1.encode f = w) (valid : (Trn1.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (trn1V x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Trn1.data rfl cf f enc
    Trn1.form.seeIndex [] (Trn1.sites f) f.rd (Trn1.result f) ?_ _ ?_
  · rw [← trn1_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [trn1V_value, site.vec]

theorem stepTrn2 (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Trn2.Fields) (cf : classifyForm w = some Trn2.form)
    (enc : Trn2.encode f = w) (valid : (Trn2.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (trn2V x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Trn2.data rfl cf f enc
    Trn2.form.seeIndex [] (Trn2.sites f) f.rd (Trn2.result f) ?_ _ ?_
  · rw [← trn2_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [trn2V_value, site.vec]

theorem stepRev16 (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Rev16.Fields) (cf : classifyForm w = some Rev16.form)
    (enc : Rev16.encode f = w) (valid : (Rev16.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (rev16V x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Rev16.data rfl cf f enc
    Rev16.form.seeIndex [] [4737,4738] f.rd (Rev16.result f) ?_ _ ?_
  · rw [← rev16_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [rev16V_value, site.vec]

theorem stepRev32 (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Rev32.Fields) (cf : classifyForm w = some Rev32.form)
    (enc : Rev32.encode f = w) (valid : (Rev32.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (rev32V x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Rev32.data rfl cf f enc
    Rev32.form.seeIndex [] [4737,4738] f.rd (Rev32.result f) ?_ _ ?_
  · rw [← rev32_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [rev32V_value, site.vec]

theorem stepRev64 (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Rev64.Fields) (cf : classifyForm w = some Rev64.form)
    (enc : Rev64.encode f = w) (valid : (Rev64.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (rev64V x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Rev64.data rfl cf f enc
    Rev64.form.seeIndex [] [4737,4738] f.rd (Rev64.result f) ?_ _ ?_
  · rw [← rev64_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [rev64V_value, site.vec]

theorem stepTbl (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Tbl.Fields) (cf : classifyForm w = some Tbl.form)
    (enc : Tbl.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (tblV x.v f))) := by
  refine stepPermuteResult good det mem nextMem hw nr hnext hc x Tbl.data rfl cf f enc
    Tbl.form.seeIndex [] [5019] f.rd (Tbl.result f) ?_ _ ?_
  · rw [← tbl_program f]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [tblV_value, site.vec]

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.VectorPermute
open IsaWitness.Forms.Impl.Forms.VectorArithmetic IsaWitness.Forms.Impl.Forms.VectorTransfer
open IsaWitness.Release.Export.TwoRunSimdSteps

set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem ext (f : Ext.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Ext.encode f = w) (cf : classifyForm w = some Ext.form)
    (valid : Ext.inRange f = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (extV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepExt (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem zip1 (f : Zip1.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Zip1.encode f = w) (cf : classifyForm w = some Zip1.form)
    (valid : (Zip1.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (zip1V x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepZip1 (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem zip2 (f : Zip2.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Zip2.encode f = w) (cf : classifyForm w = some Zip2.form)
    (valid : (Zip2.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (zip2V x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepZip2 (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem uzp1 (f : Uzp1.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Uzp1.encode f = w) (cf : classifyForm w = some Uzp1.form)
    (valid : (Uzp1.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (uzp1V x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUzp1 (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem uzp2 (f : Uzp2.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Uzp2.encode f = w) (cf : classifyForm w = some Uzp2.form)
    (valid : (Uzp2.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (uzp2V x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUzp2 (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem trn1 (f : Trn1.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Trn1.encode f = w) (cf : classifyForm w = some Trn1.form)
    (valid : (Trn1.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (trn1V x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepTrn1 (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem trn2 (f : Trn2.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Trn2.encode f = w) (cf : classifyForm w = some Trn2.form)
    (valid : (Trn2.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (trn2V x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepTrn2 (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem rev16 (f : Rev16.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Rev16.encode f = w) (cf : classifyForm w = some Rev16.form)
    (valid : (Rev16.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (rev16V x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepRev16 (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem rev32 (f : Rev32.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Rev32.encode f = w) (cf : classifyForm w = some Rev32.form)
    (valid : (Rev32.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (rev32V x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepRev32 (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem rev64 (f : Rev64.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Rev64.encode f = w) (cf : classifyForm w = some Rev64.form)
    (valid : (Rev64.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (rev64V x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepRev64 (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem tbl (f : Tbl.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Tbl.encode f = w) (cf : classifyForm w = some Tbl.form)
    :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (tblV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepTbl (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
