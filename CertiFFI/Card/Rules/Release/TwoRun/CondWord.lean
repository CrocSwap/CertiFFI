/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CondPair
public import CertiFFI.Card.Rules.Release.TwoRun.BlWord
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.GprsScope

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady btiFault Form FormData Case Prog Atom featureAt Call ProfOp)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Release.TwoRun.RetWord
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open RetBrbeF IsaWitness.Forms.TwoRun


private theorem restoreHead (s t : Regs) :
    Footprint.restore retFp s t = Footprint.restore CycleAmbient s
      ((Loc.field .__BranchTaken).copy s ((Loc.field ._PC).copy s ((Loc.field .Branchtypetaken).copy s
        ((Loc.field .BTypeNext).copy s ((Loc.bInt .SEE).copy s t))))) := by
  simp only [retFp, Footprint.restore, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem selfRestore (s : Regs) (fp : Footprint) : Footprint.restore fp s s = s := by
  induction fp with
  | nil => rfl
  | cons l ls ih =>
    change Footprint.restore ls s (l.copy s s) = _
    rw [LocAlg.copy_self,ih]

private theorem restoreQuiet {s t : Regs} (hr : Footprint.restore CycleAmbient s t = s) :
    Footprint.restore retFp s t = s := by
  have one (l : Loc) (hd : ∀ j ∈ CycleAmbient, LocAlg.overlap l j = false) {u : Regs}
      (e : Footprint.restore CycleAmbient s u = s) :
      Footprint.restore CycleAmbient s (l.copy s u) = s := by
    rw [← LocAlg.copy_restore_comm hd, e, LocAlg.copy_self]
  rw [restoreHead]
  exact one (.field .__BranchTaken) (by decide +kernel)
    (one (.field ._PC) (by decide +kernel) (one (.field .Branchtypetaken) (by decide +kernel)
      (one (.field .BTypeNext) (by decide +kernel) (one (.bInt .SEE) (by decide +kernel) hr))))

private theorem restorePC (s : Regs) (a : BitVec 64) :
    Footprint.restore retFp s (retWrite a s) = s := by
  have init : (Loc.bInt .SEE).copy s (retWrite a s) = retWrite a s := by
    have e := LocAlg.copy_self (.bInt .SEE) (retWrite a s)
    exact e
  rw [restoreHead,init]
  have eq : (Loc.field .__BranchTaken).copy s ((Loc.field ._PC).copy s
      ((Loc.field .Branchtypetaken).copy s ((Loc.field .BTypeNext).copy s (retWrite a s)))) = s := by
    simp [Loc.copy,retWrite]
  rw [eq,selfRestore]


private theorem restoreDir (s : Regs) (see : Int) (dir : Bool) :
    Footprint.restore retFp s (if dir then Register.Branchtypetaken.set .BranchType_DIR
      (Register.SEE.set see s) else Register.SEE.set see s) = s := by
  rw [restoreHead]
  cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · have e : (Loc.bInt .SEE).copy s (Register.SEE.set see s) = s := by
      simp only [Loc.copy, Register.SEE]
      congr 1
      funext k
      by_cases z : k = .SEE <;> simp [RegMap.set,z]
    rw [e]
    simp only [LocAlg.copy_self,selfRestore]
  have e : (Loc.bInt .SEE).copy s (Register.Branchtypetaken.set .BranchType_DIR
      (Register.SEE.set see s)) = Register.Branchtypetaken.set .BranchType_DIR s := by
    simp only [Loc.copy,Register.SEE,Register.Branchtypetaken]
    congr 1
    funext k
    by_cases z : k = .SEE <;> simp [RegMap.set,z]
  rw [e]
  have a : (Loc.field .BTypeNext).copy s (Register.Branchtypetaken.set .BranchType_DIR s) =
      Register.Branchtypetaken.set .BranchType_DIR s := rfl
  rw [a]
  have b : (Loc.field .Branchtypetaken).copy s
      (Register.Branchtypetaken.set .BranchType_DIR s) = s := rfl
  rw [b]
  simp only [LocAlg.copy_self,selfRestore]

open CertiFFI.Card.Rules.Release.Export.KitBranch

inductive DirectProgram : Prog → Prop
  | cond (c : BitVec 4) (imm : BitVec 19) : DirectProgram (Forms.Branch.Cond.program c imm)
  | cbz (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) :
      DirectProgram (Forms.Branch.Compare.program true sf rt imm)
  | jump (imm : BitVec 26) : DirectProgram (Forms.Branch.B.program imm)

theorem DirectProgram.runKeep {p : Prog} (hp : DirectProgram p) (s : State) (I : State → Prop)
    (same : ∀ t : State, t.regs = s.regs → t.mem = s.mem → I t)
    (dir : ∀ t : State, t.regs = Register.Branchtypetaken.set .BranchType_DIR s.regs → t.mem = s.mem → I t)
    (prof : ProfKeeps I) :
    ∃ t, p.run s = .ok () t ∧ ∃ u, I u ∧ t.mem = u.mem ∧
      (t.regs = u.regs ∨ ∃ a, t.regs = retWrite a u.regs) := by
  cases hp with
  | cond c imm =>
    obtain ⟨t,r,u,i,m,take,skip⟩ := cond_prog_run_K c imm s I same dir prof
    refine ⟨t,r,u,i,m,?_⟩
    cases e : Forms.Conditional.holds c s.regs.PSTATE
    · exact .inl (skip e)
    exact .inr ⟨_,take e⟩
  | cbz sf rt imm =>
    obtain ⟨t,r,u,i,m,take,skip⟩ := compare_prog_run_K true sf rt imm s I same dir prof
    refine ⟨t,r,u,i,m,?_⟩
    cases e : (IsZero (Forms.Branch.Compare.operand sf rt.toNat s.regs) == true)
    · exact .inl (skip e)
    exact .inr ⟨_,take e⟩
  | jump imm =>
    obtain ⟨t,r,u,i,take,m⟩ := b_prog_run_K imm s I dir prof
    exact ⟨t,r,u,i,m,.inr ⟨_,take⟩⟩

variable {form : Form} {d : FormData form}

theorem direct_decode_post {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (inv : RetStepInvF I)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V)
    (x : d.Fields) {P : List Loc} (spec : CondPair.Direct d x P)
    (hp : DirectProgram (spec.exec.prog x)) (pc : Int) {s : State} (hu : UserReady form s)
    (hs : I s) :
    ∃ t, (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
      .ok () t ∧ I t := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have prof := (inv.prof s hs).1
  refine btiStep_post_at (E := spec.exec) (see := form.seeIndex)
    (ks := []) spec.casesEq hv.step x pc hu ?_ ?_
  · intro u hu
    exact btiFault_of_btype prof.1 u hu
  intro s2 hr hm
  have sr := inv.ready s hs
  have same := IsaWitness.ModelIface.Step.Export.GprsScope.stepReady_See s form.seeIndex sr
  have dir := IsaWitness.Export.BranchWriteKeep.stepReady_dir s form.seeIndex
    .BranchType_DIR (fun h => by cases h) sr
  obtain ⟨t,hok,u,h,m,post⟩ := hp.runKeep s2 I
    (fun st h1 h2 => inv.keep _ _ hs
      ⟨h2.trans hm,IsaWitness.Export.RetWriteKeep.stepReady_same_regs (h1.trans hr) same,
        by rw [h1,hr]; exact restoreDir _ _ false⟩)
    (fun st h1 h2 => inv.keep _ _ hs
      ⟨h2.trans hm,IsaWitness.Export.RetWriteKeep.stepReady_same_regs (by rw [h1,hr]) dir,
        by rw [h1,hr]; exact restoreDir _ _ true⟩)
    (fun st op hi => by
      have r := inv.ready _ hi
      obtain ⟨t, run, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op r.off r.user
      have dbg := IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
        r.off op run
      exact ⟨t, run, inv.keep _ _ hi ⟨mem,
        IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet r mem tags ev rest dbg,
        restoreQuiet rest⟩⟩)
  refine ⟨t,hok,inv.keep _ _ h ⟨m,?_⟩⟩
  rcases post with skip | ⟨a,take⟩
  · exact ⟨IsaWitness.Export.RetWriteKeep.stepReady_same_regs skip (inv.ready _ h),
      by rw [skip]; exact selfRestore _ _⟩
  exact ⟨IsaWitness.Export.RetWriteKeep.stepReady_same_regs take
    (IsaWitness.Export.RetTargetKeep.stepReady_pcWrite u _ (inv.ready _ h)),
    by rw [take]; exact restorePC _ _⟩

open IsaWitness.Std.TwoRun IsaWitness.Forms
open IsaWitness.Std.UserView.SpeQuery (speReads)

theorem directReady {x : d.Fields} {P : List Loc} (spec : CondPair.Direct d x P) {I : State → Prop} (inv : RetStepInvF I) {s : State} (h : I s)
    (hs : Register.SEE.get s.regs = -1) : UserReady form s := by
  have u := (inv.ready s h).user
  exact ⟨u.el0, u.aarch64, u.aa64el0, hs ▸ spec.later, (fun k hk => by rw [spec.floor] at hk; cases hk),
    u.noAArch32Above, inv.impl s h, u.securityEncoding, inv.census s h⟩

variable {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]

theorem directWord {P : List Loc} {pubMem : Nat → Prop} {R I : State → Prop}
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V)
    (x : d.Fields) (hI : RetStepInvF I)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (spec : CondPair.Direct d x P) (hp : DirectProgram (spec.exec.prog x))
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (d.encode x))
      (__DecodeExecute (real := real) .__A64 (d.encode x)) := by
  refine CondPair.decode (er := er) (real := real) hv (pubMem := pubMem) (Pre := R) (I' := NoBti)
    hI.prof (fun s h => profInv_noBti (hI.prof s h).1) hf hpc hvl x spec hspe hpm hamb hI.halt
    (fun s h hr => directReady spec hI h (hR s hr)) ?_ ?_ ?_
  · intro pc s t hu h hd
    obtain ⟨u,run,hi⟩ := direct_decode_post (real := real) hI hv x spec hp pc hu h
    rw [run] at hd
    cases hd
    exact hi
  · intro pc s e t hu h he
    obtain ⟨_,run,_⟩ := direct_decode_post (real := real) hI hv x spec hp pc hu h
    rw [run] at he
    cases he
  · intro pc s e t h hr he
    obtain ⟨_,run,_⟩ := direct_decode_post (real := real) hI hv x spec hp pc (directReady spec hI h (hR s hr)) h
    rw [run] at he
    cases he

end CertiFFI.Card.Rules.Release.TwoRun
