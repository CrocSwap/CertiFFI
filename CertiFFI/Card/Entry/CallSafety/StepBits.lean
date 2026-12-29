/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdMoves
public import IsaWitness.Release.Export.TwoRunBits
public import IsaWitness.Release.Export.SvebRegFormFacts

/-! One recorded step for each vector AND, BIC, ORR, ORN, EOR, NOT, BSL, BIT, BIF, and for ORR, BIC and MVNI with a constant. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Simd (KeepsControls vectorRun writeMem)
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.VectorLogical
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

open IsaWitness.Release.Export.TwoRunSimdSteps
variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

/-- For a vector instruction that writes one register. The value is computed
from the snapshot before the write, even when a source is the destination. -/
theorem stepBitsResult (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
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

theorem stepEor (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.Eor.Fields) (cf : classifyForm w = some VectorLogical.Eor.form)
    (enc : VectorLogical.Eor.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (eorV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.Eor.data rfl cf f enc
    VectorLogical.Eor.form.seeIndex [4003] (Eor.sites f) f.rd (VectorLogical.Eor.value f) ?_ _ ?_
  · rw [eor_cases]
    exact IsaWitness.Release.Export.SvebM1b.btiCases_shapeG eorExec _ _ f _ (eor_program f) Rat
  · intro s a u site
    rw [eorV_value u f, site.vec]

theorem stepAnd (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.And.Fields) (cf : classifyForm w = some VectorLogical.And.form)
    (enc : VectorLogical.And.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (andV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.And.data rfl cf f enc
    VectorLogical.And.form.seeIndex [] (And.sites f) f.rd (VectorLogical.And.value f) ?_ _ ?_
  · rw [and_cases]
    exact IsaWitness.Release.Export.SvebM1b.btiCases_shapeG andExec _ _ f _ (and_program f) Rat
  · intro s a u site
    rw [andV_value u f, site.vec]

theorem stepOrrReg (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.OrrReg.Fields) (cf : classifyForm w = some VectorLogical.OrrReg.form)
    (enc : VectorLogical.OrrReg.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (orrRegV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.OrrReg.data rfl cf f enc
    VectorLogical.OrrReg.form.seeIndex [] (OrrReg.sites f) f.rd (VectorLogical.OrrReg.value f) ?_ _ ?_
  · rw [orrReg_cases]
    exact IsaWitness.Release.Export.SvebM1b.btiCases_shapeG orrRegExec _ _ f _ (orrReg_program f) Rat
  · intro s a u site
    rw [orrRegV_value u f, site.vec]

theorem stepBicReg (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.BicReg.Fields) (cf : classifyForm w = some VectorLogical.BicReg.form)
    (enc : VectorLogical.BicReg.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (bicRegV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.BicReg.data rfl cf f enc
    VectorLogical.BicReg.form.seeIndex [] (BicReg.sites f) f.rd (VectorLogical.BicReg.value f) ?_ _ ?_
  · rw [bicReg_cases]
    exact IsaWitness.Release.Export.SvebM1b.btiCases_shapeG bicRegExec _ _ f _ (bicReg_program f) Rat
  · intro s a u site
    rw [bicRegV_value u f, site.vec]

theorem stepOrn (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.Orn.Fields) (cf : classifyForm w = some VectorLogical.Orn.form)
    (enc : VectorLogical.Orn.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (ornV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.Orn.data rfl cf f enc
    VectorLogical.Orn.form.seeIndex [] (Orn.sites f) f.rd (VectorLogical.Orn.value f) ?_ _ ?_
  · rw [orn_cases]
    exact IsaWitness.Release.Export.SvebM1b.btiCases_shapeG ornExec _ _ f _ (orn_program f) Rat
  · intro s a u site
    rw [ornV_value u f, site.vec]

theorem stepNot (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.Not.Fields) (cf : classifyForm w = some VectorLogical.Not.form)
    (enc : VectorLogical.Not.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (notV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.Not.data rfl cf f enc
    VectorLogical.Not.form.seeIndex [] (Not.sites f) f.rd (VectorLogical.Not.value f) ?_ _ ?_
  · rw [not_cases]
    exact IsaWitness.Release.Export.SvebM1b.btiCases_shapeG notExec _ _ f _ (not_program f) Rat
  · intro s a u site
    rw [notV_value u f, site.vec]

theorem stepBsl (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.Bsl.Fields) (cf : classifyForm w = some VectorLogical.Bsl.form)
    (enc : VectorLogical.Bsl.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (bslV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.Bsl.data rfl cf f enc
    VectorLogical.Bsl.form.seeIndex [4002] (Bsl.sites f) f.rd (VectorLogical.Bsl.value f) ?_ _ ?_
  · rw [bsl_cases]
    exact IsaWitness.Release.Export.SvebM1b.btiCases_shapeG bslExec _ _ f _ (bsl_program f) Rat
  · intro s a u site
    rw [bslV_value u f, site.vec]

theorem stepBit (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.Bit.Fields) (cf : classifyForm w = some VectorLogical.Bit.form)
    (enc : VectorLogical.Bit.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (bitV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.Bit.data rfl cf f enc
    VectorLogical.Bit.form.seeIndex [4001] (Bit.sites f) f.rd (VectorLogical.Bit.value f) ?_ _ ?_
  · rw [bit_cases]
    exact IsaWitness.Release.Export.SvebM1b.btiCases_shapeG bitExec _ _ f _ (bit_program f) Rat
  · intro s a u site
    rw [bitV_value u f, site.vec]

theorem stepBif (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.Bif.Fields) (cf : classifyForm w = some VectorLogical.Bif.form)
    (enc : VectorLogical.Bif.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (bifV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.Bif.data rfl cf f enc
    VectorLogical.Bif.form.seeIndex [4000] (Bif.sites f) f.rd (VectorLogical.Bif.value f) ?_ _ ?_
  · rw [bif_cases]
    exact IsaWitness.Release.Export.SvebM1b.btiCases_shapeG bifExec _ _ f _ (bif_program f) Rat
  · intro s a u site
    rw [bifV_value u f, site.vec]

theorem stepMvni (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.Mvni.Fields)
    (apart : Movi.Unrestricted.encode (mvniFields f) &&& 3220708352#32 ≠ 788534272#32) (cf : classifyForm w = some Movi.form)
    (enc : VectorLogical.Movi.Unrestricted.encode (mvniFields f) = w) (op : Mvni.option f = some .ImmediateOp_MVNI) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (mvniV x.v f))) := by
  let g : Movi.Fields := ⟨mvniFields f, apart⟩
  refine stepBitsResult good det mem nextMem hw nr hnext hc x Movi.data rfl cf g enc
    Movi.form.seeIndex (Movi.preSites g) Imm.execSites g.val.rd (Movi.value g) ?_ _ ?_
  · have sel : Movi.option g = some .ImmediateOp_MVNI := op
    rw [← movi_selected g sel]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    change (Mvni.value f u.regs).zeroExtend 128 = _
    rw [mvniV_value u f op, site.vec]

theorem stepOrrImm (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.OrrImm.Fields)
    (apart : Movi.Unrestricted.encode (orrFields f) &&& 3220708352#32 ≠ 788534272#32) (cf : classifyForm w = some Movi.form)
    (enc : VectorLogical.Movi.Unrestricted.encode (orrFields f) = w) (op : OrrImm.option f = some .ImmediateOp_ORR) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (orrImmV x.v f))) := by
  let g : Movi.Fields := ⟨orrFields f, apart⟩
  refine stepBitsResult good det mem nextMem hw nr hnext hc x Movi.data rfl cf g enc
    Movi.form.seeIndex (Movi.preSites g) Imm.execSites g.val.rd (Movi.value g) ?_ _ ?_
  · have sel : Movi.option g = some .ImmediateOp_ORR := op
    rw [← movi_selected g sel]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    change (OrrImm.value f u.regs).zeroExtend 128 = _
    rw [orrImmV_value u f op, site.vec]

theorem stepBicImm (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.BicImm.Fields) (cf : classifyForm w = some VectorLogical.BicImm.form)
    (enc : VectorLogical.BicImm.encode f = w) (op : BicImm.option f = some .ImmediateOp_BIC) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (bicImmV x.v f))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.BicImm.data rfl cf f enc
    VectorLogical.BicImm.form.seeIndex (BicImm.preSites f) Imm.execSites f.rd (VectorLogical.BicImm.value f) ?_ _ ?_
  · rw [← bicImm_program f op]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [bicImmV_value u f op, site.vec]

/-- MVNI with MSL #16 uses the odd-mode table entry. -/
theorem stepMvniMsl (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : VectorLogical.BicImm.Fields) (cf : classifyForm w = some VectorLogical.BicImm.form)
    (enc : VectorLogical.BicImm.encode f = w) (op : BicImm.option f = some .ImmediateOp_MVNI) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (mvniV x.v (mslFields f)))) := by
  refine stepBitsResult good det mem nextMem hw nr hnext hc x VectorLogical.BicImm.data rfl cf f enc
    VectorLogical.BicImm.form.seeIndex (BicImm.preSites f) Imm.execSites f.rd (VectorLogical.BicImm.value f) ?_ _ ?_
  · rw [← msl_program f op]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    change (Mvni.value (mslFields f) u.regs).zeroExtend 128 = _
    rw [mvniV_value u (mslFields f) op, site.vec]

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.VectorLogical
open IsaWitness.Release.Export.TwoRunSimdSteps
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem eor (f : VectorLogical.Eor.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.Eor.encode f = w) (cf : classifyForm w = some VectorLogical.Eor.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (eorV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepEor (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem and (f : VectorLogical.And.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.And.encode f = w) (cf : classifyForm w = some VectorLogical.And.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (andV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepAnd (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem orrReg (f : VectorLogical.OrrReg.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.OrrReg.encode f = w) (cf : classifyForm w = some VectorLogical.OrrReg.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (orrRegV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepOrrReg (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem bicReg (f : VectorLogical.BicReg.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.BicReg.encode f = w) (cf : classifyForm w = some VectorLogical.BicReg.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (bicRegV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepBicReg (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem orn (f : VectorLogical.Orn.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.Orn.encode f = w) (cf : classifyForm w = some VectorLogical.Orn.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (ornV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepOrn (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem not (f : VectorLogical.Not.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.Not.encode f = w) (cf : classifyForm w = some VectorLogical.Not.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (notV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepNot (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem bsl (f : VectorLogical.Bsl.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.Bsl.encode f = w) (cf : classifyForm w = some VectorLogical.Bsl.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (bslV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepBsl (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem bit (f : VectorLogical.Bit.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.Bit.encode f = w) (cf : classifyForm w = some VectorLogical.Bit.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (bitV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepBit (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem «bif» (f : VectorLogical.Bif.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.Bif.encode f = w) (cf : classifyForm w = some VectorLogical.Bif.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (bifV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepBif (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem mvni (f : VectorLogical.Mvni.Fields)
    (apart : Movi.Unrestricted.encode (mvniFields f) &&& 3220708352#32 ≠ 788534272#32) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.Movi.Unrestricted.encode (mvniFields f) = w) (cf : classifyForm w = some Movi.form) (op : Mvni.option f = some .ImmediateOp_MVNI) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (mvniV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepMvni (s₀ := s) h.good h.det h.code after c n h.step k x f apart cf enc op
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem orrImm (f : VectorLogical.OrrImm.Fields)
    (apart : Movi.Unrestricted.encode (orrFields f) &&& 3220708352#32 ≠ 788534272#32) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.Movi.Unrestricted.encode (orrFields f) = w) (cf : classifyForm w = some Movi.form) (op : OrrImm.option f = some .ImmediateOp_ORR) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (orrImmV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepOrrImm (s₀ := s) h.good h.det h.code after c n h.step k x f apart cf enc op
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem bicImm (f : VectorLogical.BicImm.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.BicImm.encode f = w) (cf : classifyForm w = some VectorLogical.BicImm.form) (op : BicImm.option f = some .ImmediateOp_BIC) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (bicImmV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepBicImm (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc op
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

/-- MVNI with MSL #16 uses the odd-mode table entry. -/
theorem mvniMsl (f : VectorLogical.BicImm.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : VectorLogical.BicImm.encode f = w) (cf : classifyForm w = some VectorLogical.BicImm.form) (op : BicImm.option f = some .ImmediateOp_MVNI) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (mvniV x.v (mslFields f)))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepMvniMsl (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc op
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
