/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdMoves
public import IsaWitness.Release.Export.TwoRunFmov

/-! One recorded step for each form of FMOV with 32 or 64 bits. The form from a vector register to a general one writes the general register. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Simd (KeepsControls writeMem)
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

variable {s₀ s a u : State} {x : Snap} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {see : Int} {E : Env}
open IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Release.Export.TwoRunSimdSteps
open IsaWitness.Std.Simd (enabled_iff_access)

/-- X31 discards a result. SP is unchanged even then. -/
def withG (x : Snap) (d : BitVec 5) (v : BitVec 64) : Snap :=
  if d.toNat = 31 then x else { x with core.g := x.core.g.setIfInBounds d.toNat v }

theorem TransferRegs.gwrite {t b : State} (h : TransferRegs a t x) (d : BitVec 5) (v : BitVec 64)
    (e : b.regs = IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v t.regs) :
    TransferRegs a b (withG x d v) := by
  unfold withG
  by_cases hd : d.toNat = 31
  · rw [ite_eq_left hd]
    apply h.same
    rw [e, IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64, ite_eq_left hd]
  · rw [ite_eq_right hd]
    have g := h.base (t := b) true d v (by unfold IsaWitness.Std.Simd.writeBase; simp only [ite_true, hd, ite_false]; exact e)
    simpa only [withBase, ite_true, hd, ite_false] using g

theorem TransferSite.unchanged {b : State} {y : Snap} (site : TransferSite s₀ x s a u pc w see)
    (m : b.mem = u.mem) (v : y.core.V = x.core.V) : TransferBytes E s b y := by
  intro z hm hc
  obtain ⟨_, _, _, B⟩ := site.ready.start
  obtain ⟨_, _, reach⟩ := site.exec
  have eq := Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr B.H reach site.sep
    (hm.trans (m.trans site.mem)) hc
  refine ⟨fun q _ _ => (eq q).trans (IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset s q), ?_⟩
  intro q hq
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, eq q, v]
  exact site.pre.1.2.2.2.2 q hq

/-- Common end of an FP instruction writing one vector. -/
theorem TransferSite.fpWrite {t : State} (site : TransferSite s₀ x s a u pc w see)
    (r : t.regs = u.regs) (m : t.mem = u.mem) (d : BitVec 5) {n : Nat} (v : Regs → BitVec n) (z : BitVec 128)
    (eq : (v t.regs).zeroExtend 128 = z) :
    ∃ b, (IsaWitness.Forms.Impl.SimdReg.writeV d.toFin v).run t = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b (withLoad x d z)) a b := by
  have same : withLoad x d (v t.regs) = withLoad x d z := by
    unfold withLoad
    rw [eq, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  rw [← same]
  exact ⟨_, writeRun _ _ _, ((site.start.same r).load d _).mid (site.unchanged ((writeMem _ _ _).trans m) rfl)⟩

/-- True moves a general register to a vector. False writes a general register. -/
def genSnap (x : Snap) (k : GWidth) (toF : Bool) (d n : BitVec 5) : Snap :=
  if toF then withLoad x d (genV x.core.g x.v k d n)
  else withG x d (fmovX x.v n k.kind)

theorem TransferSite.gen (site : TransferSite s₀ x s a u pc w see) (k : GWidth) (toF : Bool) (d n : BitVec 5) :
    ∃ b, (FmovGen.program k.kind toF d n).run u = .ok () b ∧
      Mid (fun a b => TransferEnd E s a b (genSnap x k toF d n)) a b := by
  obtain ⟨t,run,r,m⟩ := gen_run k.kind toF d n u ((enabled_iff_access u).mp site.enabled).toFPAccess
  rw [run]
  have vec := (site.start.same r).vec
  cases toF
  · rw [fmov_toG_program, IsaWitness.Std.Prog.run_peek, fmovX_value, vec]
    unfold IsaWitness.Forms.Impl.GprResult.prog
    simp only [IsaWitness.Forms.Impl.BtiStep.bumps]
    refine ⟨_, rfl, ((site.start.same r).gwrite d (fmovX x.v n k.kind) rfl).mid (site.unchanged m ?_)⟩
    unfold withG
    split <;> rfl
  · rw [fmov_fromG_program, IsaWitness.Std.Prog.run_peek, fmovFromG_value, (site.start.same r).gpr]
    cases k
    · rw [fmov_write_low _ (by decide)]
      exact site.fpWrite r m d _ _ rfl
    · rw [fmov_write_low _ (by decide)]
      exact site.fpWrite r m d _ _ rfl
    · refine site.fpWrite r m d (fun r => fmovFromG x.core.g n .top +++ IsaWitness.Forms.Impl.SimdReg.readV d.toFin 64 r) (genV x.core.g x.v .top d n) ?_
      rw [readV_bank t _ _ (by decide) (by decide), vec]
      rfl

theorem stepFmovGen (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (k : GWidth) (toF : Bool) (d n : BitVec 5) (cf : classifyForm w = some FmovGen.form)
    (enc : FmovGen.encode (k.fields toF d n) = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (genSnap x k toF d n)) := by
  have shape : ∀ c ∈ FmovGen.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape FmovGen.form.seeIndex FmovGen.sites
      (FmovGen.program k.kind toF d n) (c.prog Rat (k.fields toF d n)) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨false, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ [] (FmovGen.body Rat false _) = _
      rw [gen_program]
      rfl
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨true, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ [] (FmovGen.body Rat true _) = _
      rw [gen_program]
      rfl
    cases hc
  refine memoryTimed good det mem nextMem hw hnext hc nr FmovGen.data rfl cf (k.fields toF d n) enc _ _ _ shape ?_
    (fun _ _ _ site => site.gen k toF d n)
  unfold genSnap withG
  split <;> first | rfl | split <;> rfl

theorem stepFmovImm (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (p : Precision) (imm : BitVec 8) (d : BitVec 5)
    (cf : classifyForm w = some FmovImm.form) (enc : FmovImm.encode ⟨p.ftype,imm,d⟩ = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x d (constV p imm))) := by
  have shape : ∀ c ∈ FmovImm.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape FmovImm.form.seeIndex []
      (SimdAccess.checkFpen (IsaWitness.Forms.Impl.SimdReg.writeV d.toFin (Move.value p.fmt (.immediate imm)))) (c.prog Rat (⟨p.ftype,imm,d⟩ : FmovImm.Fields)) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨false, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ [] (FmovImm.body false ⟨p.ftype,imm,d⟩) = _
      rw [const_program]
      rfl
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨true, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ [] (FmovImm.body true ⟨p.ftype,imm,d⟩) = _
      rw [const_program]
      rfl
    cases hc
  refine memoryTimed good det mem nextMem hw hnext hc nr FmovImm.data rfl cf (⟨p.ftype,imm,d⟩ : FmovImm.Fields) enc _ _ _ shape rfl ?_
  intro s a u site
  obtain ⟨t,e,r,m⟩ := checkFpen (IsaWitness.Forms.Impl.SimdReg.writeV d.toFin (Move.value p.fmt (.immediate imm))) u
    ((enabled_iff_access u).mp site.enabled).toFPAccess
  rw [e]
  exact site.fpWrite r m d _ _ (constV_value p imm _)

theorem stepFmov (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (p : Precision) (d n : BitVec 5)
    (cf : classifyForm w = some Fmov.form) (enc : Fmov.encode ⟨p.ftype,n,d⟩ = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x d (fmovV x.v n p.fmt))) := by
  have shape : ∀ c ∈ Fmov.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape Fmov.form.seeIndex [4108]
      (SimdAccess.checkFpen (IsaWitness.Std.Prog.peek (IsaWitness.Forms.Impl.SimdReg.readV n.toFin p.fmt.bits) (IsaWitness.Forms.Impl.Forms.ScalarFP.finish p.fmt d.toFin 0))) (c.prog Rat (⟨p.ftype,n,d⟩ : Fmov.Fields)) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨false, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ [] (Fmov.body false ⟨p.ftype,n,d⟩) = _
      rw [copy_program]
      rfl
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨true, ?_⟩
      change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ [] (Fmov.body true ⟨p.ftype,n,d⟩) = _
      rw [copy_program]
      rfl
    cases hc
  refine memoryTimed good det mem nextMem hw hnext hc nr Fmov.data rfl cf (⟨p.ftype,n,d⟩ : Fmov.Fields) enc _ _ _ shape rfl ?_
  intro s a u site
  obtain ⟨t,e,r,m⟩ := checkFpen (IsaWitness.Std.Prog.peek (IsaWitness.Forms.Impl.SimdReg.readV n.toFin p.fmt.bits)
    (IsaWitness.Forms.Impl.Forms.ScalarFP.finish p.fmt d.toFin 0)) u ((enabled_iff_access u).mp site.enabled).toFPAccess
  rw [e, IsaWitness.Std.Prog.run_peek, IsaWitness.Forms.Impl.Forms.ScalarFP.finish]
  apply site.fpWrite r m
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, ← (site.start.same r).vec]
  exact fmovV_value t n p.fmt

theorem stepFmovS (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : Movi.Fields) (op : Movi.op f = 0) (mode : Movi.cmode f = 15)
    (cf : classifyForm w = some Movi.form) (enc : Movi.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.val.rd (vecS f))) := by
  have same : withLoad x f.val.rd (vecS f) = withLoad x f.val.rd (Imm.repeatImm (Movi.wide f) (Movi.immediate f)) := by
    unfold withLoad vecS
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  rw [same]
  exact stepMovi good det mem nextMem hw nr hnext hc x f cf enc (vecS_op f op mode)

theorem stepFmovD (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : BicImm.Fields) (q : f.q = 1) (mode : BicImm.cmode f = 15)
    (cf : classifyForm w = some BicImm.form) (enc : BicImm.encode f = w) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (vecD f))) := by
  have shape : ∀ c ∈ BicImm.data.cases, IsaWitness.Release.Export.SvebM1b.BtiShape BicImm.form.seeIndex (BicImm.preSites f)
      (IsaWitness.Forms.Impl.VectorResult.prog Imm.execSites f.rd.toFin (BicImm.value f)) (c.prog Rat f) := by
    rw [← vecD_program f q mode]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  refine memoryTimed good det mem nextMem hw hnext hc nr BicImm.data rfl cf f enc _ _ _ shape rfl ?_
  intro s a u site
  have same : withLoad x f.rd (BicImm.value f u.regs) = withLoad x f.rd (vecD f) := by
    unfold withLoad
    rw [vecD_value f q mode, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  rw [← same]
  exact site.result Imm.execSites f.rd (BicImm.value f)

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Forms.Impl.Forms.VectorLogical
open IsaWitness.Release.Export.TwoRunSimdSteps
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem fmovGen (k : GWidth) (toF : Bool) (d n : BitVec 5) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : FmovGen.encode (k.fields toF d n) = w) (cf : classifyForm w = some FmovGen.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.genSnap x k toF d n)) := by
  obtain ⟨c, nr, ctrl⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have sh : shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then Shape.noData else Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c nr sh (Simd.stepFmovGen h.good h.det h.code after c nr h.step ctrl x k toF d n cf enc)

theorem fmovImm (p : Precision) (imm : BitVec 8) (d : BitVec 5)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : FmovImm.encode ⟨p.ftype,imm,d⟩ = w) (cf : classifyForm w = some FmovImm.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x d (constV p imm))) := by
  obtain ⟨c, nr, ctrl⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have sh : shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then Shape.noData else Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c nr sh (Simd.stepFmovImm h.good h.det h.code after c nr h.step ctrl x p imm d cf enc)

theorem fmov (p : Precision) (d n : BitVec 5)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Fmov.encode ⟨p.ftype,n,d⟩ = w) (cf : classifyForm w = some Fmov.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x d (fmovV x.v n p.fmt))) := by
  obtain ⟨c, nr, ctrl⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have sh : shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then Shape.noData else Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c nr sh (Simd.stepFmov h.good h.det h.code after c nr h.step ctrl x p d n cf enc)

theorem fmovS (f : Movi.Fields) (op : Movi.op f = 0) (mode : Movi.cmode f = 15)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : Movi.encode f = w) (cf : classifyForm w = some Movi.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.val.rd (vecS f))) := by
  obtain ⟨c, nr, ctrl⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have sh : shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then Shape.noData else Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c nr sh (Simd.stepFmovS h.good h.det h.code after c nr h.step ctrl x f op mode cf enc)

theorem fmovD (f : BicImm.Fields) (q : f.q = 1) (mode : BicImm.cmode f = 15)
    (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : BicImm.encode f = w) (cf : classifyForm w = some BicImm.form) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (vecD f))) := by
  obtain ⟨c, nr, ctrl⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have sh : shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then Shape.noData else Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c nr sh (Simd.stepFmovD h.good h.det h.code after c nr h.step ctrl x f q mode cf enc)

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
