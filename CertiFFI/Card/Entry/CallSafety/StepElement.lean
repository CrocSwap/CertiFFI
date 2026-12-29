/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunElement
public import CertiFFI.Card.Entry.CallSafety.SimdMoves

/-! One recorded step for each form of DUP, INS, UMOV and SMOV. UMOV and SMOV write a general register. -/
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

open IsaWitness.Forms.Impl.Forms.VectorTransfer
open IsaWitness.Release.Export.TwoRunSimdSteps
variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

/-- For a vector instruction that writes one register. The value is computed
from the snapshot before the write, even when a source is the destination. -/
theorem stepElementResult (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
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

theorem stepDupGeneral (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : DupGeneral.Fields) (cf : classifyForm w = some DupGeneral.form)
    (enc : DupGeneral.encode f = w) (valid : DupGeneral.valid f.imm5 f.q = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (dupG x.core.g f))) := by
  refine stepElementResult good det mem nextMem hw nr hnext hc x DupGeneral.data rfl cf f enc
    DupGeneral.form.seeIndex [] [4103] f.rd (DupGeneral.result f) ?_ _ ?_
  · rw [← dup_general_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [dupG_value, site.gpr]

theorem stepDupVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : DupVector.Fields) (cf : classifyForm w = some DupVector.form)
    (enc : DupVector.encode f = w) (valid : DupVector.valid f.imm5 f.q = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (dupV x.v f))) := by
  refine stepElementResult good det mem nextMem hw nr hnext hc x DupVector.data rfl cf f enc
    DupVector.form.seeIndex [] [4102] f.rd (DupVector.result f) ?_ _ ?_
  · rw [← dup_vector_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [dupV_value, site.vec]

theorem stepInsVector (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : InsVector.Fields) (cf : classifyForm w = some InsVector.form)
    (enc : InsVector.encode f = w) (valid : InsVector.valid f.imm5 = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (insVectorV x.v f))) := by
  refine stepElementResult good det mem nextMem hw nr hnext hc x InsVector.data rfl cf f enc
    InsVector.form.seeIndex [] [] f.rd (InsVector.result f) ?_ _ ?_
  · rw [← insVector_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [insVectorV_value, site.vec, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]

theorem stepDupScalar (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : DupScalar.Fields) (cf : classifyForm w = some DupScalar.form)
    (enc : DupScalar.encode f = w) (valid : DupScalar.valid f.imm5 = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (dupS x.v f))) := by
  refine stepElementResult good det mem nextMem hw nr hnext hc x DupScalar.data rfl cf f enc
    DupScalar.form.seeIndex [] [4102] f.rd (DupScalar.result f) ?_ _ ?_
  · rw [← dup_scalar_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [dupS_value, site.vec]

theorem stepInsGeneral (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : InsGeneral.Fields) (cf : classifyForm w = some InsGeneral.form)
    (enc : InsGeneral.encode f = w) (valid : InsGeneral.valid f.imm5 = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (insGeneralV x.v x.core.g f))) := by
  refine stepElementResult good det mem nextMem hw nr hnext hc x InsGeneral.data rfl cf f enc
    InsGeneral.form.seeIndex [] [] f.rd (InsGeneral.result f) ?_ _ ?_
  · rw [← insGeneral_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [insGeneralV_value, site.vec, site.gpr, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]

open IsaWitness.Forms.Impl.Forms.AddSubShift (writeX64)

/-- For UMOV and SMOV register 31 discards the write. -/
def withElement (x : Snap) (rd : BitVec 5) (v : BitVec 64) : Snap :=
  if rd.toNat = 31 then x else withBase x true rd v

private theorem elementFlags (x : Snap) (rd : BitVec 5) (v : BitVec 64) :
    (withElement x rd v).core.fl = x.core.fl := by
  unfold withElement withBase
  split <;> simp_all

private theorem elementRegs {a r : State} {x : Snap} (init : TransferRegs a r x)
    (rd : BitVec 5) (v : BitVec 64) :
    TransferRegs a {r with regs := writeX64 rd v r.regs} (withElement x rd v) := by
  unfold withElement
  split
  next hz =>
    apply init.same
    simp only [writeX64, hz, ite_true]
  next hz =>
    apply init.base
    simp only [IsaWitness.Std.Simd.writeBase, hz, ite_false, ite_true]

private theorem elementRun {s a u : State} {x : Snap} {see : Int}
    (site : TransferSite s₀ x s a u pc w see) (lane : Nat) (rd : BitVec 5)
    (value : Regs → BitVec 64) :
    let p := IsaWitness.Forms.Impl.GprResult.prog [] rd value
    ∃ b, (if lane = 0 then IsaWitness.Forms.Impl.SimdAccess.checkFpen p
      else IsaWitness.Forms.Impl.SimdAccess.checkAdvSimd p).run u = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b (withElement x rd (value u.regs))) a b := by
  intro p
  have ok : ∃ r, (if lane = 0 then IsaWitness.Forms.Impl.SimdAccess.checkFpen p
      else IsaWitness.Forms.Impl.SimdAccess.checkAdvSimd p).run u = p.run r ∧
      r.regs = u.regs ∧ r.mem = u.mem := by
    split
    · exact site.enabled.checkFpen p
    · exact site.enabled.checkAdvSimd p
  obtain ⟨r, run, er, em⟩ := ok
  rw [run, ← er]
  refine ⟨_, ?_, (elementRegs (site.start.same er) rd (value r.regs)).mid ?_⟩
  · rfl
  intro z hm hc
  obtain ⟨_, _, _, B⟩ := site.ready.start
  obtain ⟨_, _, reach⟩ := site.exec
  have eq := Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr B.H reach site.sep
    (hm.trans (em.trans site.mem)) hc
  refine ⟨fun q _ _ => (eq q).trans (IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset s q), ?_⟩
  intro q hq
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, eq q]
  have viewEq : (withElement x rd (value r.regs)).core.V = x.core.V := by
    unfold withElement withBase
    split <;> simp_all
  rw [viewEq]
  exact site.pre.1.2.2.2.2 q hq

theorem stepUmov (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Umov.Fields) (cf : classifyForm w = some Umov.form)
    (enc : Umov.encode f = w) (valid : Umov.valid f.imm5 f.q = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withElement x f.rd (umovX x.v f))) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr Umov.data rfl cf f enc
    Umov.form.seeIndex [] (Umov.exec.prog f) ?_ (elementFlags _ _ _) ?_
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [umov_program f valid]
    have done := elementRun (E := E) site ((Umov.selectedSize f.imm5).lane f.imm5) f.rd (Umov.result f)
    dsimp only at done
    rw [umovX_value, site.vec] at done
    exact done

theorem stepSmov (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Smov.Fields) (cf : classifyForm w = some Smov.form)
    (enc : Smov.encode f = w) (valid : Smov.valid f.imm5 f.q = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withElement x f.rd (smovX x.v f))) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr Smov.data rfl cf f enc
    Smov.form.seeIndex [] (Smov.exec.prog f) ?_ (elementFlags _ _ _) ?_
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [smov_program f valid]
    have done := elementRun (E := E) site ((Smov.selectedSize f.imm5).lane f.imm5) f.rd (Smov.result f)
    dsimp only at done
    rw [smovX_value, site.vec] at done
    exact done

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.VectorTransfer
open IsaWitness.Release.Export.TwoRunSimdSteps
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem dupGeneral (f : DupGeneral.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : DupGeneral.encode f = w) (cf : classifyForm w = some DupGeneral.form)
    (valid : DupGeneral.valid f.imm5 f.q = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (dupG x.core.g f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepDupGeneral (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem dupVector (f : DupVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : DupVector.encode f = w) (cf : classifyForm w = some DupVector.form)
    (valid : DupVector.valid f.imm5 f.q = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (dupV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepDupVector (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem insVector (f : InsVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : InsVector.encode f = w) (cf : classifyForm w = some InsVector.form)
    (valid : InsVector.valid f.imm5 = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (insVectorV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepInsVector (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem dupScalar (f : DupScalar.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : DupScalar.encode f = w) (cf : classifyForm w = some DupScalar.form)
    (valid : DupScalar.valid f.imm5 = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (dupS x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepDupScalar (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem insGeneral (f : InsGeneral.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : InsGeneral.encode f = w) (cf : classifyForm w = some InsGeneral.form)
    (valid : InsGeneral.valid f.imm5 = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (insGeneralV x.v x.core.g f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepInsGeneral (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem umov (f : Umov.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Umov.encode f = w) (cf : classifyForm w = some Umov.form)
    (valid : Umov.valid f.imm5 f.q = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withElement x f.rd (umovX x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepUmov (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

theorem smov (f : Smov.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Smov.encode f = w) (cf : classifyForm w = some Smov.form)
    (valid : Smov.valid f.imm5 f.q = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withElement x f.rd (smovX x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepSmov (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
