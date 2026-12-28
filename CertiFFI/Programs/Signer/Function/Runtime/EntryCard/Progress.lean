/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.Visits
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorReturn
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFrame
public import CertiFFI.Programs.Signer.Function.SpecProof.Proofs
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.Launch

open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std.UserView.Abi (Image)
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle (UserCycle)
open IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false
attribute [local instance] missingSysValid s3V2Top_Facts
attribute [local instance] modelFacts_ForArch modelFacts_Kit_Memory_Security
attribute [local instance] arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk
attribute [local instance] arch_ArchFacts_Fetch_FetchWord step_S3ExecSet
attribute [local instance] step_S3ExecChain step_S3MemHelpers
attribute [local instance] arch_S3Fetch modelFacts_Add_PairReads
attribute [local instance] arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
attribute [local instance] arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre
attribute [local instance] arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp
attribute [local instance] arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
attribute [local instance] arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl
attribute [local instance] s3V2Top_Leaves arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] modelFacts_Model_EndOfDecode arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] step_UserEndFrame modelFacts_Model_LocFrame_Restore
attribute [local instance] step_S3Undef arch_S3ProfileOff
attribute [local instance] arch_S3Interrupt step_S3SyncEnd
attribute [local instance] step_StepFacts arch_ArchFacts_Debug_Config
attribute [local instance] arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open
attribute [local instance] modelFacts_Model_Regime modelFacts_Model_SimdAccess
attribute [local instance] arch_ArchFacts_Open_Translate_IgpCongr

open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open SvebM1b

/-- Any property stable under a translation hop carries across the call. -/
@[expose] def KeepsWalk (s t : State) : Prop :=
  ∀ P : State → Prop, (∀ {x y}, P x → Step.Hop x y → P y) →
    P (seeReset s) → P (seeReset t)

/-- Local form obligations are indexed by a strict comparator prefix,
so the same entry contract recovers the register and memory invariant. -/
@[expose] def ComparatorForms (main : Nat) (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) (s : State) : Prop :=
  ∀ j, j < 35 → ∀ p : RunStep, RunG (UserCycle Rat Words.invNoLs64) j s p.pre →
    UserCycle Rat Words.invNoLs64 p.pre p.post →
    CertiFFI.Card.Walk.cycleEdge main k p .user k → CertiFFI.Card.Interrupt.Form P Config k p

/-- Convert the comparator run to raw actions. Obtain the frame for each
particular step at its strict prefix, including the final RET. -/
private theorem path {s u z : State} {n j : Nat} {lb pa pb a b c d e f g h : VA} {img : Image}
    (main : Nat) (k : LinuxK)
    (hyp : CalleeSummary.Hyp I0 hI0 Rat Words.invNoLs64
      (Comparator.summary lb img pa pb a b c d e f g h) s)
    (run : RunG (UserCycle Rat Words.invNoLs64) n u z)
    (pre : RunG (UserCycle Rat Words.invNoLs64) j s u)
    (el : u.regs.PSTATE.EL = 0#2) (size : j + n = 35) :
    ∃ xs ks os, OSWitness.Standard.SealStep.PathOf (user main) k u xs ks os k z ∧
      xs.length = n ∧ KeepsWalk u z ∧ ∀ st ∈ xs, SvebM1b.InLine (img.start lb) 35 st.pre.regs._PC ∧
        (∀ v : VA, v.getLsbD 55 = false → userMem st.pre v = userMem st.post v) ∧
        ∃ i < 35, RunG (UserCycle Rat Words.invNoLs64) i s st.pre ∧
          UserCycle Rat Words.invNoLs64 st.pre st.post := by
  induction run generalizing j with
  | zero => exact ⟨[],[k],[],.nil _ _,rfl,fun _ _ h => h,by simp⟩
  | @succ n u t z step _ ih =>
    have lt : j < 35 := by omega
    obtain ⟨pc,line,_⟩ := Comparator.prefix_at hyp lt pre
    have frame := Comparator.frame_step lt line step
    obtain ⟨xs,ks,os,tail,len,walk,each⟩ :=
      ih (LineCert.runG_snoc pre step) step.2.2.2 (by omega)
    obtain ⟨_, _, _, start⟩ := start_of_ready I0 hI0 Words.invNoLs64
      a b c d e f g h j u line.1.2
    obtain ⟨_, first, second⟩ := Step.cycle_hops start (Comparator.avoids lt) step
    let st : RunStep := ⟨main,false,.cycle,u,t⟩
    have one : user main k st .user k :=
      ⟨rfl,rfl,rfl,rfl,rfl,step.1,el,step.2.2.2⟩
    refine ⟨st :: xs,k :: ks,.user :: os,.cons rfl one tail,by rw [List.length_cons,len],
      fun P hop h => walk P hop (hop (hop h first) second),?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · exact ⟨⟨j,lt,pc⟩,
        (fun v low => (frame.2.2.2 v low).symm),j,lt,pre,step⟩
    · exact each p mem

/-- The comparator contract for a caller. Only the local user-cycle
premises are needed here. Confinement, the write bound and the facts
needed to resume the caller all refer to this one run. -/
theorem lessThanBitCall {s : State} {lb pa pb a b c d e f g h : VA} {img : Image}
    (main : Nat) (k : LinuxK)
    (pre : (Comparator.summary lb img pa pb a b c d e f g h).Pre s)
    (pc : s.regs._PC = img.start lb)
    (el : s.regs.PSTATE.EL = 0#2)
    (quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs) :
    ∃ xs ks os t, OSWitness.Standard.SealStep.PathOf (user main) k s xs ks os k t ∧
      xs.length = 35 ∧
      (∀ st ∈ xs, SvebM1b.InLine (img.start lb) 35 st.pre.regs._PC) ∧
      CalleeSummary.Returns (Comparator.summary lb img pa pb a b c d e f g h) s t ∧
      CalleeSummary.Resumes Rat Words.invNoLs64 s t ∧ Comparator.Frame s t ∧ KeepsWalk s t ∧
      boundedWrites (fun _ _ => False) xs ∧
      ∀ P Config, ComparatorForms main P Config k s → Supplied main P Config k s t := by
  have hyp := Comparator.hyp_of_pre (lb := lb) (img := img) (pa := pa) (pb := pb)
    (a0 := a) (a1 := b) (a2 := c) (a3 := d) (b0 := e) (b1 := f) (b2 := g) (b3 := h)
    pre pc quiet
  obtain ⟨t,run⟩ := Comparator.run_exists hyp 35 (Nat.le_refl _)
  obtain ⟨ret,resume⟩ := Comparator.returns_of_run hyp run
  obtain ⟨xs,ks,os,p,len,walk,each⟩ := path main k hyp run (.zero _) el rfl
  refine ⟨xs,ks,os,t,p,len,fun st mem => (each st mem).1,ret,resume,
    Comparator.frame_at hyp (Nat.le_refl _) run,walk,?_,?_⟩
  case refine_2 =>
    intro P Config forms
    apply CertiFFI.Card.Walk.Visits.ofPath p
    intro st mem edge
    obtain ⟨i,lt,pre,step⟩ := (each st mem).2.2
    exact supplyOfForm (forms i lt st pre step edge)
  intro left st right split v low changed
  have mem : st ∈ xs := by rw [split]; simp
  exact False.elim (changed ((each st mem).2.1 v low))

/-- D2710 (a). One uninterrupted execution from every admitted entry.
All low-half byte observations, including tagged aliases, are unchanged
at every step. The kernel is fixed throughout this execution. -/
theorem lessThanBit : LtbProgress := by
  intro r e k s x
  obtain ⟨a,b,pa,pb,ret⟩ := e
  obtain ⟨env,_,_,_,al,_,entry,sys,_⟩ := x
  have lr : (track s.regs.gpr).x30 = ret := entry.x30
  subst lr
  have pc : s.regs._PC = ltbImg.start r.base :=
    (IsaWitness.Release.Export.SvebAbiView.abiView_pc s env.level).symm.trans entry.pc
  obtain ⟨xs,ks,os,t,p,len,within,retFacts,_,frame,_,writes,_⟩ :=
    lessThanBitCall (lb := r.base) (img := ltbImg) (pa := pa) (pb := pb)
      (a := a.w0.toBitVec) (b := a.w1.toBitVec) (c := a.w2.toBitVec) (d := a.w3.toBitVec)
      (e := b.w0.toBitVec) (f := b.w1.toBitVec) (g := b.w2.toBitVec) (h := b.w3.toBitVec)
      r.main k ⟨entry,sys,al⟩ pc env.level env.pending
  have returned := retFacts.1
  have value := retFacts.2.1.1
  have el := (IsaWitness.Release.Export.SvebM1b.userKept_el frame.1.2.1).trans env.level
  refine ⟨xs,ks,os,t,p,Nat.le_of_eq len,⟨el,returned⟩,
    fun st mem early => entry.retLine (early.2 ▸ within st mem),
    ⟨?_,CertiFFI.Card.cardFrame_leaf (presV1_of_regFrameV1 env.level frame.1) ?_⟩,writes⟩
  · exact value.trans (CertiFFI.Programs.Signer.Spec.Secp256k1.Words.lessThanBitFlow_eq
      a.w0 a.w1 a.w2 a.w3 b.w0 b.w1 b.w2 b.w3)
  · intro v hv
    change (userMem t v <|> k.stored v) = (userMem s v <|> k.stored v)
    rw [show userMem t v = userMem s v from frame.2.2.2 v hv.1]

theorem XL.coverage {r : LaunchRecord} {e : LArgs} {k : LinuxK}
    {s : State} {Config : LinuxK → State → Prop} (x : XL r e k s)
    (forms : ComparatorForms r.main (SignerFootprint r) Config k s) :
    Coverage r.main (SignerFootprint r) Config k s e.ret := by
  have pureRun := lessThanBit r e k s x
  obtain ⟨a,b,pa,pb,ret⟩ := e
  obtain ⟨env,_,_,_,al,_,entry,sys,_⟩ := x
  have lr : (track s.regs.gpr).x30 = ret := entry.x30
  subst lr
  have pc : s.regs._PC = ltbImg.start r.base :=
    (IsaWitness.Release.Export.SvebAbiView.abiView_pc s env.level).symm.trans entry.pc
  obtain ⟨_,_,_,t,_,_,_,retFacts,_,frame,_,_,supported⟩ :=
    lessThanBitCall (lb := r.base) (img := ltbImg) (pa := pa) (pb := pb)
      (a := a.w0.toBitVec) (b := a.w1.toBitVec) (c := a.w2.toBitVec) (d := a.w3.toBitVec)
      (e := b.w0.toBitVec) (f := b.w1.toBitVec) (g := b.w2.toBitVec) (h := b.w3.toBitVec)
      r.main k ⟨entry,sys,al⟩ pc env.level env.pending
  have returned := retFacts.1
  have el := (IsaWitness.Release.Export.SvebM1b.userKept_el frame.1.2.1).trans env.level
  exact coverageOfVisits pureRun (supported _ _ forms) ⟨el,returned⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
