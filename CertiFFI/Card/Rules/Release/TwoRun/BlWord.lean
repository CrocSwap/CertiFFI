/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.BlReady

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady btiFault Form FormData Case Prog Atom featureAt Call ProfOp)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 30000

theorem btiStep_post_at {J : State → Prop} {form : Form} {d : FormData form} {E : BtiStep.ExecSpec d.Fields}
    {see : Int} {ks : List Nat} (hcases : d.cases = BtiStep.cases E see ks) (hstep : d.Step)
    {real : Type} [SailReal real] [SailReal.Laws real] (x : d.Fields) (pc : Int) {s : State}
    (hu : UserReady form s)
    (hbf : ∀ s2 : State, s2.regs = Register.SEE.set see s.regs → btiFault s2 = false)
    (hp : ∀ s2 : State, s2.regs = Register.SEE.set see s.regs → s2.mem = s.mem →
      ∃ t, (E.prog x).run s2 = .ok () t ∧ J t) :
    ∃ t, (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t ∧ J t := by
  have eq : ∀ c ∈ d.cases, c.ctx.Holds s.regs →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    intro c hc hctx
    unfold FormData.Step at hstep
    split at hstep
    · exact hstep c hc real x pc s hu hctx
    · exact hstep c hc real x pc s hu hctx
  by_cases hbti : featureAt s.regs .FEAT_BTI = true
  · have hmem : BtiStep.caseOn E see ks ∈ d.cases := by
      rw [hcases]; simp [BtiStep.cases]
    rw [eq _ hmem (by
      intro a ha
      simp only [BtiStep.caseOn, List.mem_singleton] at ha
      subst ha
      simp [Atom.holds, hbti])]
    obtain ⟨s2, hr, hm, he⟩ := decodePrefix_run_mem see ks _ s
    simp only [BtiStep.caseOn]
    rw [he]
    have hf : btiFault s2 = false := hbf s2 hr
    obtain ⟨t, ht, hj⟩ := hp s2 hr hm
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, hf, Bool.false_eq_true, ↓reduceIte, ht], hj⟩
  · have hmem : BtiStep.caseOff E see ks ∈ d.cases := by
      rw [hcases]; simp [BtiStep.cases]
    rw [eq _ hmem (by
      intro a ha
      simp only [BtiStep.caseOff, List.mem_singleton] at ha
      subst ha
      simpa [Atom.holds] using hbti)]
    obtain ⟨s2, hr, hm, he⟩ := decodePrefix_run_mem see ks _ s
    simp only [BtiStep.caseOff]
    rw [he]
    exact hp s2 hr hm

open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Release.TwoRun.RetWord
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open RetBrbeF

namespace RetFootprint

theorem restoreHead (s t : Regs) :
    Footprint.restore retFp s t = Footprint.restore CycleAmbient s
      ((Loc.field .__BranchTaken).copy s ((Loc.field ._PC).copy s ((Loc.field .Branchtypetaken).copy s
        ((Loc.field .BTypeNext).copy s ((Loc.bInt .SEE).copy s t))))) := by
  simp only [retFp, Footprint.restore, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem selfRestore (s : Regs) (fp : Footprint) : Footprint.restore fp s s = s := by
  induction fp with
  | nil => rfl
  | cons l ls ih =>
    change Footprint.restore ls s (l.copy s s) = _
    rw [LocAlg.copy_self,ih]

theorem restoreQuiet {s t : Regs} (hr : Footprint.restore CycleAmbient s t = s) :
    Footprint.restore retFp s t = s := by
  have one (l : Loc) (hd : ∀ j ∈ CycleAmbient, LocAlg.overlap l j = false) {u : Regs}
      (e : Footprint.restore CycleAmbient s u = s) :
      Footprint.restore CycleAmbient s (l.copy s u) = s := by
    rw [← LocAlg.copy_restore_comm hd, e, LocAlg.copy_self]
  rw [restoreHead]
  exact one (.field .__BranchTaken) (by decide +kernel)
    (one (.field ._PC) (by decide +kernel) (one (.field .Branchtypetaken) (by decide +kernel)
      (one (.field .BTypeNext) (by decide +kernel) (one (.bInt .SEE) (by decide +kernel) hr))))

theorem restorePC (s : Regs) (a : BitVec 64) :
    Footprint.restore retFp s (retWrite a s) = s := by
  have init : (Loc.bInt .SEE).copy s (retWrite a s) = retWrite a s := by
    have e := LocAlg.copy_self (.bInt .SEE) (retWrite a s)
    exact e
  rw [restoreHead,init]
  have eq : (Loc.field .__BranchTaken).copy s ((Loc.field ._PC).copy s
      ((Loc.field .Branchtypetaken).copy s ((Loc.field .BTypeNext).copy s (retWrite a s)))) = s := by
    simp [Loc.copy,retWrite]
  rw [eq,selfRestore]

end RetFootprint

open RetFootprint

private theorem restoreLink (s : Regs) (v : BitVec 64) (see : Int) :
    Footprint.restore retFp (Register.R30.set v s)
      (Register.Branchtypetaken.set .BranchType_DIRCALL
        (Register.R30.set v (Register.SEE.set see s))) = Register.R30.set v s := by
  let u := Register.R30.set v s
  have e : (Loc.bInt .SEE).copy u (Register.Branchtypetaken.set .BranchType_DIRCALL
      (Register.R30.set v (Register.SEE.set see s))) =
      Register.Branchtypetaken.set .BranchType_DIRCALL u := by
    rw [show Register.R30.set v (Register.SEE.set see s) = Register.SEE.set see u from rfl]
    simp only [Loc.copy,Register.SEE,Register.Branchtypetaken]
    congr 1
    funext k
    by_cases z : k = .SEE <;> simp [RegMap.set,z]
  rw [restoreHead]
  dsimp only [u] at e ⊢
  rw [e]
  have eq : (Loc.field .__BranchTaken).copy u ((Loc.field ._PC).copy u
      ((Loc.field .Branchtypetaken).copy u ((Loc.field .BTypeNext).copy u
        (Register.Branchtypetaken.set .BranchType_DIRCALL u)))) = u := by
    simp [Loc.copy,Register.Branchtypetaken]
  rw [eq,selfRestore]

open IsaWitness.Forms.TwoRun

theorem bl_decode_post {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (inv : RetStepInvF I)
    (link : ∀ s, I s → ∀ v, I {s with regs := Register.R30.set v s.regs})
    (x : BitVec 26) (pc : Int) {s : State} (hu : UserReady Forms.Branch.BL.form s)
    (hs : I s) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
      .ok () t ∧ I t := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have prof := (inv.prof s hs).1
  refine btiStep_post_at rfl IsaWitness.Release.FormsStep.BranchGcs.step_bl_form x pc hu ?_ ?_
  · intro u hu
    exact btiFault_of_btype prof.1 u hu
  intro s2 hr hm
  have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_link s Forms.Branch.BL.form.seeIndex
    (Forms.Branch.BL.returnAddress s.regs) (inv.ready _ hs)
  obtain ⟨t, hok, u, h, e, m⟩ := CertiFFI.Card.Rules.Release.Export.KitBranch.bl_prog_run_K x s2
    (by rw [hr]; exact CertiFFI.Card.Rules.Release.Export.ExcCallOk.gcsPushAtOff prof.2) I
    (fun st h1 h2 => inv.keep _ _ (link s hs (Forms.Branch.BL.returnAddress s.regs))
      ⟨h2.trans hm,IsaWitness.Export.RetWriteKeep.stepReady_same_regs (by rw [h1, hr]; rfl) hWK,
        by rw [h1,hr]; exact restoreLink _ _ _⟩)
    (fun st op hi => by
      have r := inv.ready _ hi
      obtain ⟨t, run, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op r.off r.user
      have dbg := IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
        r.off op run
      exact ⟨t, run, inv.keep _ _ hi ⟨mem,
        IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet r mem tags ev rest dbg,
        restoreQuiet rest⟩⟩)
  exact ⟨t, hok, inv.keep _ _ h ⟨m,IsaWitness.Export.RetWriteKeep.stepReady_same_regs e
    (IsaWitness.Export.RetTargetKeep.stepReady_pcWrite u _ (inv.ready _ h)),
    by rw [e]; exact restorePC _ _⟩⟩

open IsaWitness.Std.TwoRun IsaWitness.Forms
open IsaWitness.Std.UserView.SpeQuery (speReads)

theorem blReady {I : State → Prop} (inv : RetStepInvF I) {s : State} (h : I s)
    (hs : Register.SEE.get s.regs = -1) : UserReady Impl.Forms.Branch.BL.form s := by
  have u := (inv.ready s h).user
  exact ⟨u.el0, u.aarch64, u.aa64el0, hs ▸ (by decide), (fun k hk => nomatch hk),
    u.noAArch32Above, inv.impl s h, u.securityEncoding, inv.census s h⟩

variable {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]

theorem blWord {P : List Loc} {pubMem : Nat → Prop} {R I : State → Prop}
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid Impl.Forms.Branch.BL.data Q V)
    (x : BitVec 26) (hI : RetStepInvF I)
    (link : ∀ s, I s → ∀ v, I {s with regs := Register.R30.set v s.regs})
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P)
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.BL.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.BL.data.encode x)) := by
  refine BlPair.decode (er := er) (real := real) hv (pubMem := pubMem) (Pre := R) (I' := NoBti)
    hI.prof (fun s h => profInv_noBti (hI.prof s h).1) hf hpc hvl x hbr hspe hpm hamb hI.halt
    (fun s h hr => blReady hI h (hR s hr)) ?_ ?_ ?_
  · intro pc s t hu h hd
    obtain ⟨u,run,hi⟩ := bl_decode_post (real := real) hI link x pc hu h
    rw [run] at hd
    cases hd
    exact hi
  · intro pc s e t hu h he
    obtain ⟨_,run,_⟩ := bl_decode_post (real := real) hI link x pc hu h
    rw [run] at he
    cases he
  · intro pc s e t h hr he
    obtain ⟨_,run,_⟩ := bl_decode_post (real := real) hI link x pc (blReady hI h (hR s hr)) h
    rw [run] at he
    cases he

end CertiFFI.Card.Rules.Release.TwoRun
