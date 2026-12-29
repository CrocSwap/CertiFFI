/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdMoves
public import IsaWitness.Release.Export.TwoRunArith

/-! One recorded step for each form of vector SUB, NEG, ADDP and ADDV. -/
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
open IsaWitness.Release.Export.TwoRunSimdSteps (negV negV_value neg_program)
open IsaWitness.Release.Export.TwoRunSimdSteps (addpV addpV_value addp_program)
open IsaWitness.Release.Export.TwoRunSimdSteps (addvV addvV_value addv_program)
open IsaWitness.Release.Export.TwoRunSimdSteps (subDV subDV_value subD_program)
open IsaWitness.Release.Export.TwoRunSimdSteps (negDV negDV_value negD_program)
open IsaWitness.Release.Export.TwoRunSimdSteps (addpDV addpDV_value addpD_program)
open IsaWitness.Release.Export.TwoRunSimdSteps (subV subV_value sub_program)
variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

/-- For a vector instruction that writes one register. The value is computed
from the snapshot before the write, even when a source is the destination. -/
theorem stepArithResult (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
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

/-- SIMD integer SUB, for each legal Q and size. -/
theorem stepSub (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SubVector.Fields) (cf : classifyForm w = some SubVector.form)
    (enc : SubVector.encode f = w) (valid : (SubVector.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (subV x.v f))) := by
  refine stepArithResult good det mem nextMem hw nr hnext hc x SubVector.data rfl cf f enc
    SubVector.form.seeIndex [] [3915,3916,3917] f.rd (SubVector.result f) ?_ _ ?_
  · rw [← sub_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [subV_value, site.vec]

/-- SIMD integer NEG, for each legal Q and size. -/
theorem stepNeg (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : NegVector.Fields) (cf : classifyForm w = some NegVector.form)
    (enc : NegVector.encode f = w) (valid : (NegVector.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (negV x.v f))) := by
  refine stepArithResult good det mem nextMem hw nr hnext hc x NegVector.data rfl cf f enc
    NegVector.form.seeIndex [] [3911,3912] f.rd (NegVector.result f) ?_ _ ?_
  · rw [← neg_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [negV_value, site.vec]

/-- SIMD integer ADDP, for each legal Q and size. -/
theorem stepAddp (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : AddpVector.Fields) (cf : classifyForm w = some AddpVector.form)
    (enc : AddpVector.encode f = w) (valid : (AddpVector.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (addpV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x AddpVector.data rfl cf f enc
    AddpVector.form.seeIndex [] [3937,3938,3939] f.rd (pairValue l (AddpVector.src f) (AddpVector.srcM f)) ?_ _ ?_
  · erw [← addp_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [addpV_value u f valid, site.vec]

/-- SIMD integer ADDV, for each legal Q and size. -/
theorem stepAddv (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Addv.Fields) (cf : classifyForm w = some Addv.form)
    (enc : Addv.encode f = w) (valid : (Addv.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (addvV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x Addv.data rfl cf f enc
    Addv.form.seeIndex [] (reduceSites l) f.rd (reduceValue l (Addv.src f)) ?_ _ ?_
  · erw [← addv_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [addvV_value u f valid, site.vec]

/-- SIMD scalar SUB on D registers. -/
theorem stepSubD (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SubScalar.Fields) (cf : classifyForm w = some SubScalar.form)
    (enc : SubScalar.encode f = w) (valid : (SubScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (subDV x.v f))) := by
  refine stepArithResult good det mem nextMem hw nr hnext hc x SubScalar.data rfl cf f enc
    SubScalar.form.seeIndex [] [3915,3916,3917] f.rd (SubScalar.result f) ?_ _ ?_
  · rw [← subD_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [subDV_value, site.vec]

/-- SIMD scalar NEG on D registers. -/
theorem stepNegD (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : NegScalar.Fields) (cf : classifyForm w = some NegScalar.form)
    (enc : NegScalar.encode f = w) (valid : (NegScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (negDV x.v f))) := by
  refine stepArithResult good det mem nextMem hw nr hnext hc x NegScalar.data rfl cf f enc
    NegScalar.form.seeIndex [] [3911,3912] f.rd (NegScalar.result f) ?_ _ ?_
  · rw [← negD_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [negDV_value, site.vec]

/-- SIMD scalar ADDP on D registers. -/
theorem stepAddpD (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : AddpScalar.Fields) (cf : classifyForm w = some AddpScalar.form)
    (enc : AddpScalar.encode f = w) (valid : (AddpScalar.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (addpDV x.v f))) := by
  obtain ⟨l, valid⟩ := Option.isSome_iff_exists.mp valid
  refine stepArithResult good det mem nextMem hw nr hnext hc x AddpScalar.data rfl cf f enc
    AddpScalar.form.seeIndex [] (reduceSites l) f.rd (reduceValue l (AddpScalar.src f)) ?_ _ ?_
  · erw [← addpD_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [addpDV_value u f valid, site.vec]

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Release.Export.TwoRunSimdSteps (negV)
open IsaWitness.Release.Export.TwoRunSimdSteps (addpV)
open IsaWitness.Release.Export.TwoRunSimdSteps (addvV)
open IsaWitness.Release.Export.TwoRunSimdSteps (subDV)
open IsaWitness.Release.Export.TwoRunSimdSteps (negDV)
open IsaWitness.Release.Export.TwoRunSimdSteps (addpDV)
open IsaWitness.Release.Export.TwoRunSimdSteps (subV)
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem sub (f : SubVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SubVector.encode f = w) (cf : classifyForm w = some SubVector.form)
    (valid : (SubVector.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (subV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSub (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem neg (f : NegVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : NegVector.encode f = w) (cf : classifyForm w = some NegVector.form)
    (valid : (NegVector.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (negV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepNeg (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem addp (f : AddpVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : AddpVector.encode f = w) (cf : classifyForm w = some AddpVector.form)
    (valid : (AddpVector.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (addpV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepAddp (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem addv (f : Addv.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Addv.encode f = w) (cf : classifyForm w = some Addv.form)
    (valid : (Addv.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (addvV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepAddv (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem subD (f : SubScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : SubScalar.encode f = w) (cf : classifyForm w = some SubScalar.form)
    (valid : (SubScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (subDV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSubD (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem negD (f : NegScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : NegScalar.encode f = w) (cf : classifyForm w = some NegScalar.form)
    (valid : (NegScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (negDV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepNegD (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem addpD (f : AddpScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : AddpScalar.encode f = w) (cf : classifyForm w = some AddpScalar.form)
    (valid : (AddpScalar.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (addpDV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepAddpD (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
