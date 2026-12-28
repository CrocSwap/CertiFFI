/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Reg
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
public import CertiFFI.Card.Rules.Release.Export.LineCert.Progress
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch

open IsaWitness.Release.Export.KitBranch (ProfKeeps branchProg_run_K notTaken_run_K operand_congr pc_bt_of_ambient pc_of_projRegs userKeptV1_cycle)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 btiShape_run case_transfer extraKept_of_ambient gpr_of_ambient gpr_of_endAgree gpr_of_projRegs normAddr_id retWrite userKeptV1_trans userKept_of_ambient)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs run_peek run_test site_mem)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
open IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.ExcCallOk
open IsaWitness.Release.Export.KitBranch

local macro "uk_rfl" : tactic =>
  `(tactic| exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)

/-- Both CBNZ and TBZ test a GPR and use a PC-relative displacement. -/
structure TestSpec where
  sf : BitVec 1
  rt : BitVec 5
  pred : BitVec (Impl.Forms.Branch.Compare.size sf) → Bool
  off : BitVec 64

def TestSpec.target (q : TestSpec) (r : Regs) := r._PC + q.off

def TestSpec.program (q : TestSpec) : Prog :=
  Impl.SimdAccess.testRegs
    (fun r => q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat r))
    (.peek q.target fun addr => Impl.Forms.Branch.branchProg addr .BranchType_DIR true)
    Impl.Forms.Branch.Cond.notTaken

theorem testRun (q : TestSpec)
    (s : State) (K : State → Prop)
    (hK0 : ∀ st : State, st.regs = s.regs → st.mem = s.mem → K st)
    (hK : ∀ st : State, st.regs = Register.Branchtypetaken.set .BranchType_DIR s.regs →
      st.mem = s.mem → K st)
    (hprof : ProfKeeps K) :
    ∃ t, (TestSpec.program q).run s = .ok () t ∧
      ∃ u, K u ∧ t.mem = u.mem ∧
      ((q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat s.regs)) = true →
        t.regs = retWrite (Impl.Forms.Branch.normalizedAddress
          (Register.Branchtypetaken.set .BranchType_DIR s.regs)
          (q.target s.regs)) u.regs) ∧
      ((q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat s.regs)) = false →
        t.regs = u.regs) := by
  unfold TestSpec.program Impl.SimdAccess.testRegs
  rw [run_test]
  split
  · rename_i hc
    rw [run_peek]
    obtain ⟨t, ht, u, ku, et, mt⟩ := branchProg_run_K (q.target s.regs)
      .BranchType_DIR true s K hK hprof
    refine ⟨t, ht, u, ku, mt, fun _ => et, fun hf => ?_⟩
    simp only [hf] at hc; cases hc
  · rename_i hc
    obtain ⟨t, ht, kt⟩ := notTaken_run_K s K hK0 hprof
    exact ⟨t, ht, t, kt, rfl, fun ht' => absurd ht' (by simpa using hc), fun _ => rfl⟩

theorem testArm {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {canon : InventoryWitnesses} {c0 : Translate.Cfg}
    {acc : AccessDescriptor}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c0 acc)
    (w : BitVec 32)
    (f : Form) (D : FormData f) (hD : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (x : D.Fields) (hx : D.encode x = w) (q : TestSpec)
    (shape : ∀ c ∈ D.cases, BtiShape f.seeIndex [] q.program (c.prog real x))
    (hbti : ∀ sF sX drawn, ReachExec s sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set f.seeIndex sX.regs →
        btiFault s' = false) :
    IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv s w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ D hD w hcf x hx
      (BtiShape f.seeIndex []
        (q.program))
      shape d' hd' c' hc'
  have hb0 := hbti sF sX drawn hre
  have hR0 : StepReady sX :=
    (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
  obtain ⟨-, -, eu, -, -⟩ := site_mem f.seeIndex H hre
  have hSR : StepReady
      { sX with regs := Register.SEE.set f.seeIndex sX.regs } :=
    eu.1.1.1.1
  have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
    f.seeIndex .BranchType_DIR (fun h => by cases h) hR0
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ UserKeptV1 sX.regs t1.regs := by
    intro d' hd' c' hc'
    obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
    obtain ⟨t1, hok, u', ⟨-, uk⟩, -, htk, hnt⟩ :=
      testRun q s'
      (fun st => StepReady st ∧ UserKeptV1 sX.regs st.regs)
      (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
        (s := { sX with regs := (Register.SEE.set f.seeIndex
          sX.regs) }) (by rw [h1, e']) hSR, by rw [h1, e']; uk_rfl⟩)
      (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
        (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
          (Register.SEE.set f.seeIndex sX.regs)) })
          (by rw [h1, e']) hWK, by rw [h1, e']; uk_rfl⟩)
      (fun st op ⟨hs, hu⟩ => by
        obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
          IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
        have dbg :=
          IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
            hs.off op run
        exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
          tags ev rest dbg,
          userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩⟩)
    refine ⟨t1, hrun.trans hok, ?_⟩
    cases hc : (q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat s'.regs))
    · rw [hnt hc]; exact uk
    · rw [htk hc]; exact userKeptV1_trans uk (by uk_rfl)
  have hEL : ∀ t1 : State, UserKeptV1 sX.regs t1.regs → t1.regs.PSTATE.EL = 0#2 :=
    fun t1 hk => hk.1.2.1.trans ((congrArg (·.EL) (reach_regs hS4 H hre).2.2).trans H.ready.el0)
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
    exact ⟨t1, hok, hEL t1 hk1⟩
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr

theorem test_gpr_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (f : Form) (D : FormData f) (hD : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (x : D.Fields) (hx : D.encode x = w) (q : TestSpec)
    (shape : ∀ c ∈ D.cases, BtiShape f.seeIndex [] q.program (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set f.seeIndex s0.regs →
        btiFault s' = false)
    (hlow : (q.target s.regs).toNat < 2 ^ 55)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = (if q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat s.regs) then
        q.target s.regs else s.regs._PC + 4#64) ∧
      t.regs.gpr = s.regs.gpr ∧ Register.BTypeNext.get t.regs = 0#2 ∧
      ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ t.mem = sExec.mem := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ D hD w' hcf x hx
        (BtiShape f.seeIndex []
          (q.program))
        shape d' hd' c' hc'
    have hb0 := hbti sX hreach0
    have hR0 : StepReady sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    obtain ⟨-, -, eu, -, -⟩ := site_mem f.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set f.seeIndex sX.regs } :=
      eu.1.1.1.1
    have hbX : Register.__BranchTaken.get sX.regs = false :=
      (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
        H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ hre).2
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      f.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    let K : State → Prop := fun st => StepReady st ∧ st.regs.gpr = sX.regs.gpr ∧
      st.mem = sX.mem ∧ st.regs._PC = sX.regs._PC ∧ Register.__BranchTaken.get st.regs = false
    have hprofK : ProfKeeps K := fun st op ⟨hs, hg, hmm, hp, hb⟩ => by
      obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
      have dbg :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
          hs.off op run
      obtain ⟨ep, eb⟩ := pc_bt_of_ambient rest
      exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
        tags ev rest dbg, (gpr_of_ambient rest).trans hg, mem.trans hmm, ep.trans hp,
        eb.trans hb⟩
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ t1.regs.gpr = sX.regs.gpr ∧
          t1.mem = sX.mem ∧
          ((q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat sX.regs)) = true →
            t1.regs._PC = Impl.Forms.Branch.normalizedAddress
              (Register.Branchtypetaken.set .BranchType_DIR
                (Register.SEE.set f.seeIndex sX.regs))
              (q.target
                (Register.SEE.set f.seeIndex sX.regs)) ∧
            Register.__BranchTaken.get t1.regs = true) ∧
          ((q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat sX.regs)) = false →
            t1.regs._PC = sX.regs._PC ∧ Register.__BranchTaken.get t1.regs = false) := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, ug, um, up, ub⟩, hm, htk, hnt⟩ :=
        testRun q s' K
          (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { sX with regs := (Register.SEE.set f.seeIndex
              sX.regs) }) (by rw [h1, e']) hSR,
            by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX⟩)
          (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
            (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
              (Register.SEE.set f.seeIndex sX.regs)) })
              (by rw [h1, e']) hWK,
            by rw [h1, e']; rfl, h2.trans m', by rw [h1, e']; rfl, by rw [h1, e']; exact hbX⟩)
          hprofK
      have hps : Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat s'.regs =
          Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat sX.regs :=
        operand_congr (by rw [e']; rfl)
      refine ⟨t1, hrun.trans hok, ?_, hm.trans um, fun hh => ?_, fun hh => ?_⟩
      · cases hc : (q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat s'.regs))
        · rw [hnt hc]; exact ug
        · rw [htk hc]; exact ug
      · rw [← hps] at hh
        rw [htk hh, e']; exact ⟨rfl, rfl⟩
      · rw [← hps] at hh
        rw [hnt hh]; exact ⟨up, ub⟩
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hg1, hm1, htk, hnt⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hproj
      have hpcX : sExec.regs._PC = s.regs._PC := pc_of_projRegs hproj hs0 hR0.user.el0
      have hop : Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat sExec.regs =
          Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat s.regs := operand_congr hg
      refine ⟨?_, ?_, hendp.btypeNextZero, sExec, hreach0,
        hendp.memPreserved.trans hm1⟩
      · rw [hendp.pcAdvance, ← hop]
        cases hh : q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat sExec.regs)
        · obtain ⟨hp1, hb1⟩ := hnt (by simp [hh])
          simp only [hb1, Bool.false_eq_true, ↓reduceIte, hp1, hpcX]
        · obtain ⟨hp1, hb1⟩ := htk (by simp [hh])
          simp only [hb1, ↓reduceIte, hp1]
          have htg : q.target
              (Register.SEE.set f.seeIndex sExec.regs) =
                q.target s.regs := by
            simp only [TestSpec.target]
            rw [← hpcX]; rfl
          rw [htg, normAddr_id _ _ hlow]
      · rw [gpr_of_endAgree (hend' hok), hg1, hg]
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

theorem test_userV1_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (f : Form) (D : FormData f) (hD : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (x : D.Fields) (hx : D.encode x = w) (q : TestSpec)
    (shape : ∀ c ∈ D.cases, BtiShape f.seeIndex [] q.program (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set f.seeIndex s0.regs →
        btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ D hD w' hcf x hx
        (BtiShape f.seeIndex []
          (q.program))
        shape d' hd' c' hc'
    have hb0 := hbti sX hreach0
    have hR0 : StepReady sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have hPS : sX.regs.PSTATE = s.regs.PSTATE := (reach_regs hS4 H hre).2.2
    obtain ⟨-, -, eu, -, -⟩ := site_mem f.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set f.seeIndex sX.regs } :=
      eu.1.1.1.1
    have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_dir sX
      f.seeIndex .BranchType_DIR (fun h => by cases h) hR0
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ UserKeptV1 sX.regs t1.regs := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      obtain ⟨t1, hok, u', ⟨-, uk⟩, -, htk, hnt⟩ :=
        testRun q s'
        (fun st => StepReady st ∧ UserKeptV1 sX.regs st.regs)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.SEE.set f.seeIndex
            sX.regs) }) (by rw [h1, e']) hSR, by rw [h1, e']; uk_rfl⟩)
        (fun st h1 _ => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := (Register.Branchtypetaken.set .BranchType_DIR
            (Register.SEE.set f.seeIndex sX.regs)) })
            (by rw [h1, e']) hWK, by rw [h1, e']; uk_rfl⟩)
        (fun st op ⟨hs, hu⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg,
            userKeptV1_trans hu ⟨userKept_of_ambient rest, extraKept_of_ambient rest⟩⟩)
      refine ⟨t1, hrun.trans hok, ?_⟩
      cases hc : (q.pred (Impl.Forms.Branch.Compare.operand q.sf q.rt.toNat s'.regs))
      · rw [hnt hc]; exact uk
      · rw [htk hc]; exact userKeptV1_trans uk (by uk_rfl)
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, hk1⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact userKeptV1_cycle hproj hPS hs0 hk1 (hend' hok)
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
