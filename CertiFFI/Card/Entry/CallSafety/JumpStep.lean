/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JumpForm
public import CertiFFI.Card.Entry.CallSafety.ThroughStep
public import CertiFFI.Card.Walk.Pac.Keeps
public import CertiFFI.Card.Walk.Pac.Steps
public import CertiFFI.Card.Walk.Pac.Empty
public import CertiFFI.Card.Walk.Pac.Function
public import CertiFFI.Card.Walk.EnvelopeSys
public import CertiFFI.Card.Entry.CallSafety.Anywhere
public import CertiFFI.Card.Walk.OpStepBranch
public import CertiFFI.Card.Walk.TerminalRet
public import CertiFFI.Card.Walk.CallFrames
public import CertiFFI.Card.Walk.Unguarded
public import CertiFFI.Card.Entry.CallSafety.NowAssumed
public import IsaWitness.Release.Export.TwoRunIndirectBranch
public import IsaWitness.ModelIface.Step.Export.BranchWriteKeep
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import OSWitness.Standard.V1CallLinuxDefs

/-! The step of a jump through a pointer (`BR`), for each of the 31 registers and for guarded and unguarded pages: the machine comes to the address in the register, no general register
and no memory changes, and the processor remembers that it came by a jump (`BTYPE` 1 or 3). -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Through
open IsaWitness.Release.Export.IndirectBranch
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Walk.Pac
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3RebuildMem
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Std.UserView.Decode IsaWitness.ModelIface.Step.S3Pac
open IsaWitness.Release.Export.Walk.Region (ownWrites_of_noWrite)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
local notation "Pad" => IsaWitness.Forms.Impl.EodCases.eodW
local notation "Lead" => IsaWitness.Forms.Impl.BtiStep.decodePrefix
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.System.Missing11
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.CardCycle (FormRunOkAt userCycle_of_el0)
open IsaWitness.Release.Export.CardProgress (noNmi_of_intCfg quiet_cycleTakePending)
open IsaWitness.Release.Export.KitBranch (ProfKeeps branchProg_run_K returnAddress_eq userKeptV1_cycle)
open IsaWitness.Release.Export.SvebM1b (BtiShape ExtraKept UserKeptV1 btiCases_shapeG btiShape_run
  canon_eq_full case_transfer eretTop extraKept_of_ambient extraKept_of_endAgree fetchScopeAt
  gpr_of_ambient gpr_of_endAgree gpr_of_projRegs hfw_of_fetch hti_of_s3 kit_hend_of next_btypeNext
  normAddr_id reachFetchHyp reach_regs retWrite run_bump run_peek run_setRegs run_skip run_test
  site_bti site_mem userKeptV1_trans userKept_of_ambient)
open IsaWitness.Release.Export.Proof (projRegs_of_execForm)
open IsaWitness.Release.Export.Walk (AtExec BranchOk Ready)
open IsaWitness.Release.Export.Walk.Pac (agree_before no_bti pad_run)
open IsaWitness.Release.Export.S3Rebuild (Start NextWordFacts next_agree next_noReset)
open IsaWitness.Release.Export.S3RebuildCfg (CfgCarry cfgAt_of_agree cfgCarry_of_agree cfgCarry_of_hyp
  noAlignCheck_of_agree pstate_IL_of_agree pstate_SS_of_agree rLocs rLocs_sub rebuildAvoid
  rebuildLocs rebuildLocs_reach tc_sub)
open IsaWitness.Release.Export.S3RebuildMem (dataBacked_of_taken littleEndian_of_agree)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_emu agree_nRW agree_seeReset
  agree_tstate answers_unique census_of_agree kmc_of_agree midLocs mid_facts nonSecure_of_agree
  secEnc_of_agree)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP userP_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitMem (InFootX OwnWritesView Untagged)
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open Sail ArmFull ArmFull.Functions

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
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

local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

structure BrPost (s t : State) (x : Branch.BR.Fields) : Prop where
  cycle : UserCycle Rat fullInventory s t
  log : Logged s t
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : ExtraKept s.regs t.regs
  pc : t.regs._PC = Branch.Indirect.target x.Rn s.regs
  gpr : t.regs.gpr = s.regs.gpr
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  frame : ∀ q, el0ReadByte? t q = el0ReadByte? (seeReset s) q

/-- `BrPost`, and how the machine remembers the jump. -/
structure BrBtiPost (s t : State) (x : Branch.BR.Fields) : Prop where
  post : BrPost s t x
  btype : t.regs.PSTATE.BTYPE = 1#2 ∨ t.regs.PSTATE.BTYPE = 3#2

/-- One cycle of `BR Xn`. -/
theorem brGuarded {s : State} {pc : BitVec 64} (x : Branch.BR.Fields)
    (r : Ready s pc (Branch.BR.encode x)) (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (low : (Branch.Indirect.target x.Rn s.regs).toNat < 2 ^ 55) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ BrBtiPost s t x := by
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have exec := @br_run s pc _ x r bt (br_cf x) rfl
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have arm : FormRunOkAt Rat fullInventory (seeReset s) (Branch.BR.encode x) := by
    intro sf a e drawn d cs hr hf
    obtain ⟨he, b, hb, mKept, -⟩ := exec ⟨sf, drawn, hr⟩ hf
    refine ⟨b, hb, ?_⟩
    rw [mKept.1.2.1, he, (reach_regs hS4 H hr).2.2]
    exact r.el
  obtain ⟨t, cyc⟩ := IsaWitness.Release.Export.Walk.Ready.progress r (br_nr x) arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B (br_av x) cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  have hend := kit_hend_of (w := Branch.BR.encode x) H B.hcs B.hWR B.hRS cyc.1
  have hout := cyc.2.1
  cases hout with
  | exc cls h => exact absurd h (cyc.2.2.1 cls)
  | instr v sFetch a e b d cs hform hfetch hexec hmid he _ =>
    have hword := hfw_of_fetch B.hfetch _ _ hfetch
    subst v
    have ha := hend a e b d cs hform hexec
    obtain ⟨hes, y, hok, mKept, mGpr, mMem, mPc, mTaken, mNext, mInstr⟩ := exec hexec hform
    have hm : (cs.prog Rat d.fields).run e = .ok () b := by
      rcases hmid with h | ⟨h, _⟩
      · exact h
      · rw [hok] at h; cases h
    rw [hok] at hm
    cases hm
    subst e
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hp := projRegs_of_execForm IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (IsaWitness.Release.Export.CanonDraws.canon_seeClean _ rfl)
      (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe _ rfl Rat)
      H hre hform
    have hbr := IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ hre
    have hps := (reach_regs hS4 H hre).2.2
    have hk := userKeptV1_cycle hp hps r.el mKept (ha hok)
    have hg : a.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
    have htarget : Branch.Indirect.target x.Rn a.regs = Branch.Indirect.target x.Rn s.regs := by
      simp [Branch.Indirect.target, Branch.Compare.gprValue, hg]
    have htpc : t.regs._PC = Branch.Indirect.target x.Rn s.regs := by
      simp only [he.pcAdvance, mTaken, ↓reduceIte, mPc (by rw [htarget]; exact low), htarget]
    have htgpr : t.regs.gpr = s.regs.gpr := by
      rw [gpr_of_endAgree (ha hok), mGpr, hg]
    have frame := Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr H hre sep (he.memPreserved.trans mMem) cfg
    have hti : Register.__ThisInstr.get b.regs = (Branch.BR.encode x) := by
      rw [mInstr]
      exact hti_of_s3 hS4 H (Branch.BR.encode x) sF a drawn hre
    have hne : (Register.__ThisInstr.get b.regs).extractLsb' 12 20 ≠ eretTop := by
      rw [hti]; exact br_ne_eret x
    have hbt : t.regs.PSTATE.BTYPE = 1#2 ∨ t.regs.PSTATE.BTYPE = 3#2 := by
      rw [he.btypeUpdate hne]; exact mNext
    exact ⟨t, cyc.1, cyc.2.2.2, ⟨⟨cyc, logged cyc.1, hk.1.2.2.2.2.2.2, hk.2, htpc, htgpr,
      hk.1.1, frame⟩, hbt⟩⟩

/-! ## The step in the words of the claim -/
theorem stepBr {E : Env} {pc target : BitVec 64} {rn : BitVec 5} {s u : State} {out : StateSnap}
    (good : E.Safe) (det : CodeDet E.code)
    (code : E.code pc (Branch.BR.encode ⟨rn⟩))
    (targetCode : ∃ w, E.code target w)
    (hrn : rn.toNat < 31) (hreg : out.g[rn.toNat] = target)
    (atPc : At E pc u) (snapU : atSnap s out u) :
    ∃ v, Jumps E target u v ∧
      Walks (seeReset s) (seeReset v) ∧
      v.regs.gpr = out.g ∧
      v.regs.SP_EL0 = out.sp ∧
      (∀ q, Untagged q → memory v q = out.V q) := by
  obtain ⟨atPC, w', mem', cur⟩ := atPc
  have hw' : w' = Branch.BR.encode ⟨rn⟩ := det pc w' _ mem' code
  subst hw'
  obtain ⟨targetW, targetMem⟩ := targetCode
  have htarget : Branch.Indirect.target rn u.regs = target := by
    unfold Branch.Indirect.target Branch.Compare.gprValue
    simp only [hrn, ↓reduceDIte, snapU.2.1, hreg]
  have hlow : (Branch.Indirect.target rn u.regs).toNat < 2 ^ 55 := by
    rw [htarget]
    have := good.low target targetW targetMem
    omega
  obtain ⟨v, _, _, ⟨post, hbtype⟩⟩ := brGuarded ⟨rn⟩ cur.ready cur.bt cur.sep hlow
  have hvpc : v.regs._PC = target := post.pc.trans htarget
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B (br_av ⟨rn⟩) post.cycle
  have wuv : Walks (seeReset u) (seeReset v) := .snoc (.snoc (.refl _) h1) h2
  have wsv : Walks (seeReset s) (seeReset v) := snapU.1.trans wuv
  have half : target.getLsbD 55 = pc.getLsbD 55 := by
    rw [good.half targetMem, good.half code]
  have frame := ownWrites_of_noWrite (W := TagClosed (anyBranch E).writes) (fun q _ => post.frame q)
  have img : ∀ q b, E.code q b → FetchAt v q b := by
    intro q b hb
    apply (cur.image q b hb).keep cur.ready post.cycle (br_av ⟨rn⟩)
    intro i hi
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
    exact post.frame _
  obtain ⟨r', sm'⟩ := ready_advancePending cur.ready cur.small (br_av ⟨rn⟩) post.cycle hvpc half (img target targetW targetMem)
  have hrun : Run (anyBranch E) 1 u v :=
    Run.ofStep (anyBranch_safe good) code atPC cur post.cycle wuv (next_agree B (br_av ⟨rn⟩) post.cycle)
      post.extra post.vec frame False.elim
  refine ⟨v, ⟨hrun, ⟨hvpc, hbtype, targetW, targetMem, r', sm', h2.rdd (h1.rdd cur.sep), img⟩, post.gpr⟩,
    wsv, ?_, post.sp.trans snapU.2.2.1, ?_⟩
  · exact post.gpr.trans snapU.2.1
  · intro q hq
    unfold memory
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, post.frame q]
    exact snapU.2.2.2.2 q hq

end CertiFFI.Card.Entry.CallSafety.Claim.Through
end
