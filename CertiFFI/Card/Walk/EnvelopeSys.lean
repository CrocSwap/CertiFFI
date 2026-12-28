/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.RegionTemplates
public import CertiFFI.Card.Walk.Mrs
public import CertiFFI.Card.Rules.Release.Export.KitEnvelopeSys
public import IsaWitness.Release.Export.TwoRunCardNoRetryG
import IsaWitness.Release.Export.UserSveReached
import IsaWitness.Release.Export.TwoRunNop

/-!
# `CertiFFI.Card.Walk.EnvelopeSys`: `SB`, `MRS DIT`, `MSR DIT, #imm`, `MSR SSBS, #imm`, `MSR DIT, Xt`

Generic walk-level step lifters for the 5 AArch64 system instructions used by
DIT/SSBS/SB system-instruction envelope sequences (D2936 Step 2b). Proves `Agree rebuildLocs`, `PSTATE.BTYPE = 0#2`,
`CycleReadyKept ∧ userP`, `DataMemoryBacked`, and `Cursor` advancement directly from the
instruction's concrete execution (without requiring `FormAvoidsOkPL` / `Continues` / `NonRaiserWord`).
Also defines `Region.SysRun` (`ExtraKeptNoDitSsbs`) with lossless `Run.toSysRun` and `SysRun.toRun`.
-/

open IsaWitness.Release.Export.CardCycle (FormRunOkAt userCycle_of_el0)
open IsaWitness.Release.Export.CardProgress (noNmi_of_intCfg quiet_cycleTakePending)
open IsaWitness.Release.Export.CycleKeepsUser (agree_emu mid_facts)
open IsaWitness.Release.Export.KitMem (OwnWritesView)
open IsaWitness.Release.Export.S3Rebuild (next_noReset see_rebuildLocs)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree cfgCarry_of_agree cfgCarry_of_hyp noAlignCheck_of_agree pstate_IL_of_agree pstate_SS_of_agree rLocs rLocs_sub rebuildLocs rebuildLocs_end rebuildLocs_reach tc_sub)
open IsaWitness.Release.Export.S3RebuildMem (dataBacked_of_taken littleEndian_of_agree)
open IsaWitness.Release.Export.SvebM1b (ExtraKept btiShape_run case_transfer eretTop extraKept_of_endAgree extraKept_of_prefix fetchScopeAt gpr_of_endAgree gpr_of_projRegs hfw_of_fetch hti_of_s3 kit_hend_of next_btypeNext site_bti userKept_of_endAgree)
open IsaWitness.Release.Export.Walk (BranchOk)
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Assumptions.L1CycleStartPremises357S (chip osMaintained runState word)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_nRW agree_seeReset agree_tstate answers_unique census_of_agree kmc_of_agree midLocs nonSecure_of_agree secEnc_of_agree seeSet_restore)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP userP_det)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.S3RebuildCfg (CfgCarry)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp reach_regs)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Cycle.Proof.S3V2
open IsaWitness.Std.TwoRun
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.CodeFetchView
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Forms.System.Missing11
open IsaWitness.Release.Export.FormInventory (fullInventory)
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
open IsaWitness.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.Release.Export.CardNoRetryG
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Walk.Region
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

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

/-- `ExtraKept` minus `PSTATE.DIT` and `PSTATE.SSBS` (for regions that toggle DIT/SSBS). -/
def ExtraKeptNoDitSsbs (A B : Regs) : Prop :=
  B.FPCR = A.FPCR ∧
  B.bank_BitVec_64 .TPIDR_EL0 = A.bank_BitVec_64 .TPIDR_EL0 ∧
  B.bank_BitVec_64 .TPIDRRO_EL0 = A.bank_BitVec_64 .TPIDRRO_EL0

theorem extraKeptNoDitSsbs_refl (A : Regs) : ExtraKeptNoDitSsbs A A := ⟨rfl, rfl, rfl⟩

theorem extraKeptNoDitSsbs_trans {A B C : Regs}
    (h1 : ExtraKeptNoDitSsbs A B) (h2 : ExtraKeptNoDitSsbs B C) : ExtraKeptNoDitSsbs A C :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem extraKept_toNoDitSsbs {A B : Regs} (h : ExtraKept A B) : ExtraKeptNoDitSsbs A B :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

theorem extraKeptNoDitSsbs_toExtraKept {A B : Regs} (h : ExtraKeptNoDitSsbs A B)
    (hdit : B.PSTATE.DIT = A.PSTATE.DIT) (hssbs : B.PSTATE.SSBS = A.PSTATE.SSBS) :
    ExtraKept A B :=
  ⟨h.1, hdit, hssbs, h.2.1, h.2.2⟩

/-- Like `Region.Run`, but with `ExtraKeptNoDitSsbs` so blocks containing `MSR DIT`/`MSR SSBS`
can compose and later recover `Region.Run` via `SysRun.toRun` once DIT/SSBS are restored. -/
structure Region.SysRun (E : Env) (n : Nat) (s t : State) : Prop where
  path : ∀ (main : Nat) (k : LinuxK), ∃ xs ks os,
    PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = n ∧ ∀ st ∈ xs, Within E st
  walk : Walks (seeReset s) (seeReset t)
  agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs
  extra : ExtraKeptNoDitSsbs s.regs t.regs
  vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128
  frame : OwnWritesView s t (TagClosed E.writes)

theorem Region.Run.toSysRun {E : Env} {n : Nat} {s t : State} (r : Run E n s t) :
    Region.SysRun E n s t :=
  ⟨r.path, r.walk, r.agree, extraKept_toNoDitSsbs r.extra, r.vec, r.frame⟩

theorem Region.SysRun.toRun {E : Env} {n : Nat} {s t : State} (r : Region.SysRun E n s t)
    (hdit : t.regs.PSTATE.DIT = s.regs.PSTATE.DIT)
    (hssbs : t.regs.PSTATE.SSBS = s.regs.PSTATE.SSBS) :
    Run E n s t :=
  ⟨r.path, r.walk, r.agree, extraKeptNoDitSsbs_toExtraKept r.extra hdit hssbs, r.vec, r.frame⟩

theorem Region.SysRun.refl (E : Env) (s : State) : Region.SysRun E 0 s s :=
  (Run.refl E s).toSysRun

theorem Region.SysRun.append {E : Env} {i j : Nat} {s t u : State}
    (x : Region.SysRun E i s t) (y : Region.SysRun E j t u) :
    Region.SysRun E (i + j) s u := by
  refine ⟨?_, x.walk.trans y.walk, agree_comp x.agree y.agree,
    extraKeptNoDitSsbs_trans x.extra y.extra, fun r => (y.vec r).trans (x.vec r),
    fun q lo out => (y.frame q lo out).trans (x.frame q lo out)⟩
  intro main k
  obtain ⟨xs, _, _, p, len, each⟩ := x.path main k
  obtain ⟨ys, _, _, r, size, all⟩ := y.path main k
  obtain ⟨ms, ns, join⟩ := Table.concat p r
  refine ⟨xs ++ ys, ms, ns, join, by rw [List.length_append, len, size], ?_⟩
  intro st mem
  rcases List.mem_append.mp mem with h | h
  · exact each st h
  · exact all st h

theorem Region.SysRun.ofStep {E : Env} {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (good : E.Safe) (mem : E.code pc w) (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w)
    (cyc : UserCycle Rat fullInventory s t)
    (walk : Walks (seeReset s) (seeReset t))
    (agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (extra : ExtraKeptNoDitSsbs s.regs t.regs)
    (vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128)
    (frame : OwnWritesView s t (TagClosed E.writes))
    (clear : E.clears → t.regs.PSTATE.BTYPE = 0#2) :
    Region.SysRun E 1 s t := by
  refine ⟨?_, walk, agree, extra, vec, frame⟩
  intro main k
  let st : RunStep := ⟨main, false, .cycle, s, t⟩
  have action : cycleEdge main k st .user k :=
    ⟨rfl, rfl, rfl, rfl, rfl, cyc.1, cur.ready.el, cyc.2.2.2⟩
  refine ⟨[st], [k, k], [.user], .cons rfl action (.nil _ _), rfl, ?_⟩
  intro x hx
  cases List.mem_singleton.mp hx
  exact ⟨atPC.symm ▸ good.miss pc w mem, atPC.symm ▸ good.region pc w mem,
    frame, w, atPC.symm ▸ cur, clear⟩

/-- Generic post-state bundle for a non-memory system instruction, including `Agree rebuildLocs`
and `PSTATE.BTYPE = 0#2` directly (without requiring `FormAvoidsOkPL`). -/
structure SysPost (s t : State) (gpr' : Vector (BitVec 64) 31)
    (dit' ssbs' : BitVec 1) : Prop where
  cycle : UserCycle Rat fullInventory s t
  agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs
  btype : t.regs.PSTATE.BTYPE = 0#2
  pc : t.regs._PC = s.regs._PC + 4#64
  gpr : t.regs.gpr = gpr'
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  flags : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
  dit : t.regs.PSTATE.DIT = dit'
  ssbs : t.regs.PSTATE.SSBS = ssbs'
  extra : ExtraKeptNoDitSsbs s.regs t.regs
  vec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  frame : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q

private theorem kept_of_agree {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State}
    (B : Start Rat fullInventory s c acc w sF)
    (hAg : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (hcyc : UserCycle Rat fullInventory s t) :
    CycleReadyKept (seeReset t) ∧ userP (seeReset t) := by
  have hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs (seeReset s).regs (seeReset t).regs :=
    fun l hl => hAg l (IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub l hl)
  have hP' : userP (seeReset t) := userP_det _ _ hS B.hP
  obtain ⟨hrun, hout, hnoexc, htEL0⟩ := hcyc
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  obtain ⟨sX, sMid, hW, hM0, hED0⟩ := mid_facts H B.hcs B.hWR B.hRS hrun hout hnoexc
  have hM : Agree midLocs sMid.regs (seeReset t).regs :=
    agree_comp hM0 (agree_seeReset (by decide) t)
  have hED : (seeReset t).regs.bank_BitVec_32 ._EDSCR = sMid.regs.bank_BitVec_32 ._EDSCR := hED0
  have htEL : (seeReset t).regs.PSTATE.EL = 0#2 := htEL0
  have hSEE : Register.SEE.get (seeReset t).regs < 0 := by
    show (Register.SEE.set (-1) t.regs).bank_Int .SEE < 0
    simp [Register.SEE, Regs.ref_Int_set, RegMap.set]
  refine ⟨?_, hP'⟩
  have hK := B.hK
  clear hM0 hED0 htEL0 hrun hout hnoexc hP' hAg B H
  generalize seeReset t = u at hS hM hED htEL hSEE ⊢
  obtain ⟨⟨⟨hOff, hUser, hCyc, -⟩, hNS⟩, hEF, hKMC, -, -, -⟩ := hW
  obtain ⟨hU, hScope, hEmu⟩ := hK
  have eF := featureAt_of_agree hS (by decide)
  have hNSt : NonSecureCycle u.regs := nonSecure_of_agree hM hNS
  have hcensus : CensusReady u.regs := census_of_agree hS hU.census
  have hKMCt : KernelMaintainedCfg u.regs :=
    kmc_of_agree hM hED.symm hKMC hcensus.encoding.mairEncodings
  have hsync : CycleSynchronousEntryConfig u.regs :=
    syncCfg_of_agree hM (by decide) (by decide) (by decide) hEF.1
  have hnRW : u.regs.PSTATE.nRW = 0#1 := by rw [← agree_nRW hM (by decide)]; exact hUser.aarch64
  have hNA : featureAt u.regs .FEAT_AA32EL1 = false ∧ featureAt u.regs .FEAT_AA32EL2 = false ∧
      featureAt u.regs .FEAT_AA32EL3 = false :=
    ⟨(eF _).symm.trans hU.noAArch32Above.1, (eF _).symm.trans hU.noAArch32Above.2.1,
      (eF _).symm.trans hU.noAArch32Above.2.2⟩
  have hUserT : Debug.UserCtx u :=
    ⟨htEL, hnRW, hNA, secEnc_of_agree hM hUser.securityEncoding, (eF _).symm.trans hU.aa64el0,
      hcensus.pmuCounters⟩
  have hOffT : Debug.Off u := by
    obtain ⟨wv, hw, hde, tda, st⟩ := hOff.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers sMid)
    have eB : Exception.edscrB u.regs = Exception.edscrB sMid.regs := by
      unfold Exception.edscrB
      simp only [Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32, Regs.ref_BitVec_64,
        hED, ← IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 hM (reg := .MDCCSR_EL0) (by decide)]
    have e0 := answers_unique hOff.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers sMid)
    have eO := IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 hM (reg := .OSECCR_EL1) (by decide)
    have hecc := IsaWitness.Std.Debug.edeccr_answers u
    rw [show BitVec.slice (Register.OSECCR_EL1.get u.regs) 0 32 = 0#32 by
      show BitVec.slice (u.regs.bank_BitVec_64 .OSECCR_EL1) 0 32 = 0#32
      rw [← eO]; exact e0.symm] at hecc
    refine ⟨?_, ⟨⟨Exception.edscrB u.regs, IsaWitness.Std.Debug.edscr_answers u, ?_, ?_, ?_⟩,
      hecc, ?_⟩, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUserT hNSt
      hKMCt, ?_, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUserT hNSt
      hKMCt⟩
    · show _get_MDSCR_EL1_Type_SS (u.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1 ∧
        _get_MDSCR_EL1_Type_MDE (u.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
      rw [← IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 hM (reg := .MDSCR_EL1) (by decide)]; exact hOff.mdscr
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
    · show _get_EDECR_Type_RCE (u.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_OSUCE (u.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_SS (u.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_PME (u.regs.bank_BitVec_32 .EDECR) = 0#1
      rw [← IsaWitness.Release.Export.TwoRunRegAgree.agree_bank32 hM (reg := .EDECR) (by decide)]; exact hOff.noHalt.edecr
    · show u.regs.bank_Bool .SPESampleInFlight = false
      rw [← IsaWitness.Release.Export.TwoRunRegAgree.agree_bankBool hM (reg := .SPESampleInFlight) (by decide)]; exact hOff.speIdle
  obtain ⟨⟨-, -, -, -, -, -, -, -, hpar⟩, -, -⟩ := hsync
  obtain ⟨sa, sb, sc, sd, se⟩ := hScope
  refine ⟨⟨htEL, hnRW, (eF _).symm.trans hU.aa64el0, hNA, hpar, hUserT.securityEncoding, hcensus,
    ?_, ?_, ⟨hKMCt, hOffT, ?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_, (eF _).symm.trans sc, (eF _).symm.trans sd, ?_⟩,
    ?_⟩
  · exact hSEE
  · rcases hU.noTx with h | h
    · exact .inl ((eF _).symm.trans h)
    · exact .inr (by rw [← agree_tstate hS (by decide)]; exact h)
  · show (u.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
    rw [← IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 hS (reg := .OSECCR_EL1) (by decide)]; exact hU.cfg.catchQuiet
  · show u.regs.«__emulator_termination_opcode» = none
    rw [← agree_emu hS (by decide)]; exact hU.cfg.cycleReady.emulatorOff
  · show u.regs.bank_BitVec_32 .EDESR = 0#32
    rw [← IsaWitness.Release.Export.TwoRunRegAgree.agree_bank32 hM (reg := .EDESR) (by decide)]; exact hCyc.edesrZero
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans sa
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .PMUSERENR_EL0) rfl (by decide)).symm.trans sb
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans se
  · show u.regs.«__emulator_termination_opcode» = none
    rw [← agree_emu hS (by decide)]; exact hEmu

private theorem cycle_hops_of_agree {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State}
    (B : Start Rat fullInventory s c acc w sF)
    (hAg : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (hcyc : UserCycle Rat fullInventory s t) :
    ∃ sX, Step.Hop (seeReset s) sX ∧ Step.Hop sX (seeReset t) := by
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid hend _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have hFH := reachFetchHyp B.H
    have hW : ExecW sX sMid := by
      rcases hmid with h | ⟨h, hel⟩
      · exact (instrOk_phases H B.hcs B.hWR B.hRS hrun hreach hform h).1
      · exact (instrTaken_phases H B.hcs B.hWR B.hRS hrun hreach hform h hel).1
    have aX : Agree ArchFacts.translationControlLocs (seeReset s).regs sX.regs :=
      InstrFrame.reachExec_agree (fun l hl => rebuildLocs_reach l (tc_sub l hl))
        IsaWitness.Export.S4.s4_fetchInstr hFH hreach
    have hcfg : ∀ va, cfgAt (seeReset t) va = cfgAt sX va := fun va =>
      (cfgAt_of_agree hAg va).trans
        (IsaWitness.Export.C2.cfgAtControlLocal (seeReset s) sX va aX).symm
    obtain ⟨ti, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr hFH hreach
    exact ⟨sX, ⟨ti, cfg⟩,
      takenInv_congr' hend.memPreserved hend.tagsPreserved hW.2.2.2.2.2, hcfg⟩

private theorem dataBacked_of_agree {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State}
    (B : Start Rat fullInventory s c acc w sF)
    (hAg : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (hK : CycleReadyKept (seeReset t))
    (hcyc : UserCycle Rat fullInventory s t) : DataMemoryBacked (seeReset t) := by
  have hle : ∀ k : AccessType, runVal (BigEndian k) (seeReset t) = some false :=
    littleEndian_of_agree hAg
      ⟨B.H.ready.el0, B.H.ready.aarch64, B.H.ready.noAArch32Above, B.H.ready.aa64el0⟩
      ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.noAArch32Above, hK.ready.aa64el0⟩
      B.H.hdataBacked.littleEndian
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid hend _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have hFH := reachFetchHyp B.H
    have hBX : DataMemoryBacked sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame hFH hreach B.H.memCfg).2.1
    have hW : ExecW sX sMid := by
      rcases hmid with h | ⟨h, hel⟩
      · exact (instrOk_phases H B.hcs B.hWR B.hRS hrun hreach hform h).1
      · exact (instrTaken_phases H B.hcs B.hWR B.hRS hrun hreach hform h hel).1
    have aX : Agree ArchFacts.translationControlLocs (seeReset s).regs sX.regs :=
      InstrFrame.reachExec_agree (fun l hl => rebuildLocs_reach l (tc_sub l hl))
        IsaWitness.Export.S4.s4_fetchInstr hFH hreach
    have hcfg : ∀ va, cfgAt (seeReset t) va = cfgAt sX va := fun va =>
      (cfgAt_of_agree hAg va).trans
        (IsaWitness.Export.C2.cfgAtControlLocal (seeReset s) sX va aX).symm
    have hTI : TakenInv sX (seeReset t) :=
      takenInv_congr' hend.memPreserved hend.tagsPreserved hW.2.2.2.2.2
    exact dataBacked_of_taken hBX hcfg hTI hle

/-- Advance `Region.At` and produce a 1-step `Region.SysRun` from `SysPost`, without
requiring `Continues w` or `FormAvoidsOkPL`! -/
theorem Region.stepSysNoWriteOfPost {E : Env} (good : E.Safe) {pc nextPC : BitVec 64}
    {w nextW : BitVec 32} {s t : State} {gpr' : Vector (BitVec 64) 31} {dit' ssbs' : BitVec 1}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w)
    (post : SysPost s t gpr' dit' ssbs') (hp : t.regs._PC = nextPC) :
    Region.SysRun E 1 s t ∧ At E nextPC t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨c, a, f, B⟩ := cur.ready.start
  have hAg := post.agree
  have cyc := post.cycle
  obtain ⟨sX, h1, h2⟩ := cycle_hops_of_agree B hAg cyc
  have img : ∀ q b, E.code q b → FetchAt t q b := by
    intro q b hb
    obtain ⟨img0, hi, hw0⟩ := (cur.image q b hb).image
    refine ⟨(cur.image q b hb).aligned, (cur.image q b hb).static, img0,
      Step.CodeImg.keep h1 h2 (fun i hi' => ?_) hi, hw0⟩
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
    exact post.frame _ (good.codeByteLow hb hi')
  have ft := img nextPC nextW nextMem
  have hin : InScope (seeReset s) (seeReset s).regs._PC a c := by cases B.H.tr <;> assumption
  have cfg := hin.cfg
  obtain ⟨_, hh, _⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree cfg hAg

  have half : nextPC.getLsbD 55 = pc.getLsbD 55 := by rw [good.half nextMem, good.half mem]
  have half' : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    change t.regs._PC.getLsbD 55 = s.regs._PC.getLsbD 55
    rw [hp, cur.ready.atPC, half]
  have cfg' : cfgAt (seeReset t) (seeReset t).regs._PC = some c :=
    (cfgAt_of_agree hAg _).trans ((SvebViewKeep.cfgAt_sameHalf (seeReset s) _ _ half').trans cfg)
  obtain ⟨imgN, hiN, eqN⟩ := ft.image
  have codeN := hiN.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at codeN
  have backN := hiN.backed (k := 0) (by decide)
  simp only [BitVec.add_zero] at backN
  obtain ⟨hK, hP⟩ := kept_of_agree B hAg cyc
  have hC : CfgCarry (seeReset t) := cfgCarry_of_agree hAg (cfgCarry_of_hyp B.H)
  have hM : Mem.Store.MemPremises (seeReset t) :=
    ⟨hC.lse2, hC.noMTE2, noAlignCheck_of_agree hAg B.H.ready.el0 B.H.ready.noAArch32Above
      ⟨0, B.H.hdataBacked.cfg 0⟩ B.H.memCfg.noAlignCheck⟩
  have hnoStep : (seeReset t).regs.PSTATE.SS = 0#1 :=
    (pstate_SS_of_agree hAg).symm.trans B.H.noStep
  have hnoIllegal : (seeReset t).regs.PSTATE.IL = 0#1 :=
    (pstate_IL_of_agree hAg).symm.trans B.H.hnoIllegal
  have hnoReset : BttNotReset (seeReset t).regs := next_noReset B cyc
  have hCE : CycleExecReady (seeReset t) :=
    ⟨⟨hK.ready.cfg.debugOff,
      ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.noAArch32Above,
       hK.ready.securityEncoding, hK.ready.aa64el0, hK.ready.census.pmuCounters⟩,
      hK.ready.cfg.cycleReady, hnoReset⟩, hC.nonSecure⟩
  have pt : (seeReset t).regs._PC = nextPC := hp
  obtain ⟨acc', hacc', hIn'⟩ := fetchScopeAt hCE cfg' (by rw [pt] at cfg' ⊢; exact backN c cfg')
  have hoa : c.oaBits < 56 := cur.small c cfg
  have stF := ft.static
  rw [← eqN] at stF
  obtain ⟨cls, l, i, e, k, retry, _, _⟩ := stF
  have hdb : DataMemoryBacked (seeReset t) := dataBacked_of_agree B hAg hK cyc
  have hpa := IsaWitness.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset t) hoa
  have eF := featureAt_of_agree hAg (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, IsaWitness.Std.Cycle.InstrFrame.cfgLocs]))
  have halN : (seeReset t).regs._PC.toNat % 4 = 0 := by rw [pt]; exact ft.aligned
  have hcodeN := pt.symm ▸ codeN
  obtain ⟨hW, -, tr, res⟩ := IsaWitness.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := fullInventory) hacc' hIn' hM halN hpa hcodeN cls l i e k
    (fun h => B.H.ls64Out (by rw [eF]; exact h)) B.H.invCanon
  obtain ⟨-, -, hrd⟩ := IsaWitness.Release.Export.WordRunOfCode.fetchRun_of_code
    hacc' hIn' hM halN hpa hcodeN
  have startT : L1CycleStartPremises357S fullInventory fullInventory (seeReset t) c acc' :=
    { chip := ⟨hK.ready.aa64el0, hK.ready.noAArch32Above, hK.ready.implementationParameters,
        hK.ready.securityEncoding, hK.ready.census, hC.intCfg, hC.nonSecure, hC.gcsEnRes0,
        hC.ls64Dep, hC.noMteStoreOnly, hC.mte4PAuth2, ⟨hC.esm, hC.pien⟩⟩
      osMaintained := ⟨hK.ready.cfg.software, hK.ready.cfg.debugOff, hK.ready.cfg.catchQuiet,
        hK.ready.cfg.cycleReady, hC.syncCfg, hM, hC.pmuUserOff, hnoStep, hdb⟩
      word := hW
      runState := ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.seeClean, hK.ready.noTx, hacc', tr,
        res, hnoReset, hnoIllegal⟩ }
  have H' := OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG startT
  have hword := word_of_startG startT
  have hWR : WitnessedRetry fullInventory (seeReset t) c acc' := by
    intro alt halt pa a0 g0 p0 hok f0 f1 h0 hab
    rw [hrd alt halt pa a0 g0 p0 hok] at h0 hab
    exact retry f0 f1 h0 hab
  have scope0 : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset t) :=
    ⟨hK.ready.el0, hK.ready.aarch64, hnoIllegal, halN,
      hK.ready.cfg.debugOff.mdscr.1, ⟨acc', c, hacc', hIn'⟩⟩
  obtain ⟨sF', hrunF⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (seeReset t) scope0 _ (IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code hcodeN)
  have hStart : ∃ c' acc'' sF'', Start Rat fullInventory t c' acc'' nextW sF'' := by
    rw [← eqN]
    exact ⟨c, acc', sF', H', hK.scope, hWR,
      IsaWitness.Release.Export.Memory.Translation.Scope357.runScope_of_word357S Rat fullInventory _ H'.invCanon hword,
      IsaWitness.Release.Instruction.Translation.Scope357.retryScope_of_word357S Rat fullInventory _ H'.invCanon hword,
      hrunF, hK, hP⟩
  have r' : Ready t nextPC nextW :=
    ⟨hp, cyc.2.2.2, ⟨by rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono cyc with h | h; exact h; exact h.trans cur.ready.quiet.1, by have hreg : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs := hh; rw [hreg]; exact cur.ready.quiet.2⟩, next_btypeNext cyc, ft.aligned, ⟨_, _, _, _, eqN, codeN⟩,
      fun j hj => hiN.backed hj, hStart⟩
  have sm' : Small t := by
    intro d hd
    change cfgAt (seeReset t) (seeReset t).regs._PC = some d at hd
    rw [cfg'] at hd; cases hd; exact hoa
  have cur' : Cursor E.code t nextPC nextW :=
    ⟨r', sm', post.btype, h2.rdd (h1.rdd cur.sep), img⟩
  have walk : Walks (seeReset s) (seeReset t) := .snoc (.snoc (.refl _) h1) h2
  have hfr : OwnWritesView s t (TagClosed E.writes) := fun q lo _ => by
    rw [← IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset s]; exact post.frame q lo
  exact ⟨Region.SysRun.ofStep good mem atPC cur cyc walk hAg post.extra post.vec hfr (fun _ => post.btype),
    hp, nextW, nextMem, cur'⟩

private theorem feat_reach {canon : InventoryWitnesses} {u sX : State} {sF : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon fullInventory u c acc) (hre : ReachExec u sF sX drawn w) :
    sX.regs.FeatureImpl = u.regs.FeatureImpl := by
  have hAg := IsaWitness.Std.Cycle.InstrFrame.reachExec_agree
    Step.mrsLocs_disjoint IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp H) hre
  have h := congrArg (fun q : Regs => q.FeatureImpl) (hAg (.field .FeatureImpl) (by decide))
  simpa [Loc.copy] using h.symm

private theorem no_gpr_rebuild : ∀ l ∈ rebuildLocs, ∀ i, (Loc.gpr i).overlaps l = false := by
  decide +kernel

private theorem no_dit_rebuild : ∀ l ∈ rebuildLocs, (Loc.pstate .DIT).overlaps l = false := by
  decide +kernel

private theorem no_ssbs_rebuild : ∀ l ∈ rebuildLocs, (Loc.pstate .SSBS).overlaps l = false := by
  decide +kernel

private theorem agree_see_rebuild (k : Int) (r : Regs) :
    Agree rebuildLocs r (Register.SEE.set k r) := by
  intro l hl
  exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore (seeSet_restore k r)
    (fun y hy => by rw [List.mem_singleton] at hy; subst hy; exact see_rebuildLocs l hl) l (by simp)

private theorem agree_dit_rebuild (d : BitVec 1) (r : Regs) :
    Agree rebuildLocs r { r with PSTATE := { r.PSTATE with DIT := d } } := by
  intro l hl
  exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
    (KitEnvelopeSys.dit_frame_regs d r)
    (fun y hy => by rw [List.mem_singleton] at hy; subst hy; exact no_dit_rebuild l hl) l (by simp)

private theorem agree_ssbs_rebuild (d : BitVec 1) (r : Regs) :
    Agree rebuildLocs r { r with PSTATE := { r.PSTATE with SSBS := d } } := by
  intro l hl
  exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
    (KitEnvelopeSys.ssbs_frame_regs d r)
    (fun y hy => by rw [List.mem_singleton] at hy; subst hy; exact no_ssbs_rebuild l hl) l (by simp)

/-- Generic cycle prover for any non-memory system instruction whose case programs all succeed
with `.ok () u`, `u.mem = sX.mem`, and `u.regs = fn sX.regs`. Discharges `¬ NoTargetRetryV2`,
`Agree rebuildLocs`, and `PSTATE.BTYPE = 0#2` directly (no `FormAvoidsOkPL` / `NonRaiserWord`). -/
private theorem sysNoMemCycle {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w)
    (ne : w.extractLsb' 12 20 ≠ eretTop)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (fn : Regs → Regs)
    (hrun : ∀ sF sX drawn (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
      ReachExec (seeReset s) sF sX drawn w → classify fullInventory w = some d →
      cs ∈ d.witness.spec.cases →
      ∃ u, (cs.prog Rat d.fields).run sX = .ok () u ∧ u.mem = sX.mem ∧ u.regs = fn sX.regs)
    (hfn_pc : ∀ q, (fn q)._PC = q._PC)
    (hfn_bt : ∀ q, Register.__BranchTaken.get (fn q) = Register.__BranchTaken.get q)
    (hfn_el : ∀ q, (fn q).PSTATE.EL = q.PSTATE.EL)
    (hfn_sp : ∀ q, (fn q).SP_EL0 = q.SP_EL0)
    (hfn_fl : ∀ q, (fn q).PSTATE.N = q.PSTATE.N ∧ (fn q).PSTATE.Z = q.PSTATE.Z ∧
      (fn q).PSTATE.C = q.PSTATE.C ∧ (fn q).PSTATE.V = q.PSTATE.V)
    (hfn_vec : ∀ q (i : Fin 32), ((fn q)._Z[i]).extractLsb' 0 128 = (q._Z[i]).extractLsb' 0 128)
    (hfn_ex : ∀ q, ExtraKeptNoDitSsbs q (fn q))
    (hfn_reb : ∀ q, Agree rebuildLocs q (fn q))
    (hfn_ti : ∀ q, Register.__ThisInstr.get (fn q) = Register.__ThisInstr.get q)
    (hfn_bn : ∀ q, Register.BTypeNext.get (fn q) = Register.BTypeNext.get q)
    (gpr' : Vector (BitVec 64) 31) (dit' ssbs' : BitVec 1)
    (hfn_gpr : ∀ sX, projRegs sX = projRegs (seeReset s) →
      sX.regs.PSTATE = (seeReset s).regs.PSTATE → (fn sX.regs).gpr = gpr')
    (hfn_dit : ∀ sX, projRegs sX = projRegs (seeReset s) →
      sX.regs.PSTATE = (seeReset s).regs.PSTATE → (fn sX.regs).PSTATE.DIT = dit')
    (hfn_ssbs : ∀ sX, projRegs sX = projRegs (seeReset s) →
      sX.regs.PSTATE = (seeReset s).regs.PSTATE → (fn sX.regs).PSTATE.SSBS = ssbs') :
    ∃ t, SysPost s t gpr' dit' ssbs' := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hIn : InScope (seeReset s) (seeReset s).regs._PC acc c := by cases H.tr <;> assumption
  have al : (seeReset s).regs._PC.toNat % 4 = 0 := by
    change s.regs._PC.toNat % 4 = 0; rw [r.atPC]; exact r.aligned
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  obtain ⟨b0, b1, b2, b3, eq, code⟩ := r.code
  have fw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w := by
    change fetchWord? (seeReset s) s.regs._PC = some w
    rw [r.atPC, ← eq]
    exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code
  have fetchOk := fun s4 drawn (hr : ReachFetch (seeReset s) s4 drawn) =>
    IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hr fw sc
  have hw0 : ∀ sF sX drawn w', ReachExec (seeReset s) sF sX drawn w' → w' = w := by
    rintro sF sX drawn w' ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', h⟩ := fetchOk s4 drawn hRF
    rw [h] at hF; cases hF; rfl
  have user : Debug.UserCtx (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above, H.ready.securityEncoding,
      H.ready.aa64el0, H.ready.census.pmuCounters⟩
  obtain ⟨req, s1, hd, htpi, -⟩ :=
    quiet_cycleTakePending user (noNmi_of_intCfg H.intCfg) r.quiet
  obtain ⟨t, hrunC, hout, hcase, -⟩ :=
    s3_body_of_notTaken_proved Rat fullInventory (seeReset s) c acc H B.hcs B.hWR B.hRS hd htpi
  have hnoRetry : ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t := by
    rintro ⟨sF, sX, drawn, w', d, cs, e, s1', e', tE, reach, cl, hc, _, hrun', _⟩
    have := hw0 sF sX drawn w' reach; subst this
    obtain ⟨u, hok, _⟩ := hrun sF sX drawn d cs reach cl hc
    rw [hok] at hrun'; cases hrun'
  have arm : FormRunOkAt Rat fullInventory (seeReset s) w := by
    intro sF sX sExec drawn d cs hre hform
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd', rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨u, hok, _, hreg⟩ := hrun sF sExec drawn d cs hre hd' hcs
      refine ⟨u, hok, ?_⟩
      rw [hreg, hfn_el]
      exact (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).2.2.2.1.1.1.1.user.el0
    · obtain ⟨u, hok, _⟩ := hrun sF sX drawn d0 c0' hre hd0 hc0'
      rw [hok] at herr; cases herr
  have hel : t.regs.PSTATE.EL = 0#2 := by
    rcases hcase with h | ⟨cls, hs⟩ | hr
    · exact h
    · exfalso
      cases hs with
      | fetch _ s4 _ drawn hreach hseg _ _ =>
        obtain ⟨_, hok4⟩ := fetchOk s4 drawn hreach
        rw [hok4] at hseg; cases hseg
      | taken _ sF sX sExec _ drawn w' d cs hexec hform hrun' _ _ =>
        have := hw0 sF sX drawn w' hexec; subst this
        obtain ⟨_, hok', _⟩ := arm sF sX sExec drawn d cs hexec hform
        rw [hok'] at hrun'; cases hrun'
      | undefined sF sX sExec _ drawn w' d cs _ hexec hform hrun' _ _ _ =>
        have := hw0 sF sX drawn w' hexec; subst this
        obtain ⟨_, hok', _⟩ := arm sF sX sExec drawn d cs hexec hform
        rw [hok'] at hrun'; cases hrun'
    · exact absurd hr hnoRetry
  have hout' : CycleOutcome Rat fullInventory (seeReset s) t := by
    rcases hout with h | h
    · exact h
    · exact absurd h hnoRetry
  have cyc : UserCycle Rat fullInventory s t := userCycle_of_el0 hrunC hout' hel
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hfw := hfw_of_fetch B.hfetch
  have cyc0 := cyc
  obtain ⟨_, houtC, hnexc, _⟩ := cyc
  cases houtC with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw' : w' = w := hfw w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, hre⟩ := hexec
    have ha := hend sX sExec sMid d cs hform ⟨sF, drawn, hre⟩
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd', rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨u, hok, hmem, hreg⟩ := hrun sF sExec drawn d cs hre hd' hcs
      have hmid' : (cs.prog Rat d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'; cases hmid'
      have last := ha hok
      have hproj : projRegs sExec = projRegs (seeReset s) := congrArg UserRegsSve.toUserRegs
        (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) hre).2.2.2.2.2.2.2.2
      have hPx : sExec.regs.PSTATE = (seeReset s).regs.PSTATE :=
        (reach_regs hS4 H hre).2.2
      obtain ⟨hpcX, hbtX⟩ := IsaWitness.Std.SveV1.reachedPc (reachFetchHyp H) hre
      have hU := userKept_of_endAgree last
      have hX := extraKept_of_endAgree last
      have agT : Agree rebuildLocs (seeReset s).regs t.regs := by
        have a1 := InstrFrame.reachExec_agree rebuildLocs_reach hS4 (reachFetchHyp H) hre
        have a2 : Agree rebuildLocs sExec.regs sMid.regs := by rw [hreg]; exact hfn_reb sExec.regs
        have a3 : Agree rebuildLocs sMid.regs t.regs := fun l hl => last l (rebuildLocs_end l hl) l (by simp)
        exact agree_comp a1 (agree_comp a2 a3)
      have ag : Agree rebuildLocs (seeReset s).regs (seeReset t).regs :=
        agree_comp agT (agree_seeReset see_rebuildLocs t)
      have hbt : t.regs.PSTATE.BTYPE = 0#2 := by
        have a1 : Agree [.field .BTypeNext] (seeReset s).regs sExec.regs :=
          InstrFrame.reachExec_agree (by decide) hS4 (reachFetchHyp H) hre
        have bn := congrArg (fun q : Regs => Register.BTypeNext.get q) (a1 _ (List.mem_singleton.mpr rfl))
        simp [Loc.copy, Register.BTypeNext] at bn
        have ti : Register.__ThisInstr.get sMid.regs = w := by
          rw [hreg, hfn_ti]
          exact hti_of_s3 hS4 H w sF sExec drawn hre
        rw [hendp.btypeUpdate (by rw [ti]; exact ne), hreg, hfn_bn]
        exact bn.symm.trans r.next
      have hpc : t.regs._PC = s.regs._PC + 4#64 := by
        have hbtX' : Register.__BranchTaken.get sExec.regs = false := hbtX
        rw [hendp.pcAdvance, hreg, hfn_bt, hbtX']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfn_pc, hpcX]; rfl
      have hgpr : t.regs.gpr = gpr' := by
        rw [gpr_of_endAgree last, hreg]
        exact hfn_gpr sExec hproj hPx
      have hsp : t.regs.SP_EL0 = s.regs.SP_EL0 := by
        rw [hU.1, hreg, hfn_sp]
        exact (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) hre).2.2.2.1
      have hfl : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
          t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
        have hf1 := hfn_fl sExec.regs
        rw [hreg] at hU
        refine ⟨hU.2.2.1.trans (hf1.1.trans (congrArg (fun p => p.N) hPx)),
          hU.2.2.2.1.trans (hf1.2.1.trans (congrArg (fun p => p.Z) hPx)),
          hU.2.2.2.2.1.trans (hf1.2.2.1.trans (congrArg (fun p => p.C) hPx)),
          hU.2.2.2.2.2.1.trans (hf1.2.2.2.trans (congrArg (fun p => p.V) hPx))⟩
      have hdit : t.regs.PSTATE.DIT = dit' := by
        rw [hX.2.1, hreg]; exact hfn_dit sExec hproj hPx
      have hssbs : t.regs.PSTATE.SSBS = ssbs' := by
        rw [hX.2.2.1, hreg]; exact hfn_ssbs sExec hproj hPx
      have hex : ExtraKeptNoDitSsbs s.regs t.regs := by
        have hex0 := extraKept_toNoDitSsbs (extraKept_of_prefix hproj hPx)
        have hex1 := hfn_ex sExec.regs
        rw [← hreg] at hex1
        exact extraKeptNoDitSsbs_trans (extraKeptNoDitSsbs_trans hex0 hex1) (extraKept_toNoDitSsbs hX)
      have hvec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
        intro i
        rw [hU.2.2.2.2.2.2 i, hreg, hfn_vec]
        exact congrFun (congrArg UserRegs.vlow hproj) i
      have hfr : ∀ q : BitVec 64, q.getLsbD 55 = false →
          el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ =>
        Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal hS4 H hre sep
          (hendp.memPreserved.trans hmem)
          (fun q => by rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]; exact cfgAt_of_agree ag q) q
      exact ⟨t, cyc0, ag, hbt, hpc, hgpr, hsp, hfl, hdit, hssbs, hex, hvec, hfr⟩
    · obtain ⟨u, hok, _⟩ := hrun sF sX drawn d0 c0' hre hd0 hc0'
      rw [hok] at herr; cases herr

/-- HINT #0 has a successful done case even though the HINT family can raise SEE. -/
theorem nopStep {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w)
    (enc : IsaWitness.Forms.Impl.Forms.System.Hint.encode ⟨0#4, 0#3, by decide +kernel⟩ = w)
    (ne : w.extractLsb' 12 20 ≠ eretTop)
    (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    ∃ t, SysPost s t s.regs.gpr s.regs.PSTATE.DIT s.regs.PSTATE.SSBS := by
  subst w
  obtain ⟨_, _, _, B⟩ := r.start
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  refine sysNoMemCycle r ne sep (fun q => Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Hint.form.seeIndex q)
    (fun sF sX drawn d cs hre hcl hcs => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun q => agree_see_rebuild _ q) (fun _ => rfl) (fun _ => rfl)
    s.regs.gpr s.regs.PSTATE.DIT s.regs.PSTATE.SSBS
    (fun _ hp _ => gpr_of_projRegs hp)
    (fun _ _ hP => congrArg (fun p => p.DIT) hP)
    (fun _ _ hP => congrArg (fun p => p.SSBS) hP)
  have shape := IsaWitness.Release.Export.Nop.nop_case (real := Rat) d hcl cs hcs
  have hb := site_bti hS4 IsaWitness.Forms.Impl.Forms.System.Hint.form.seeIndex B.H hre bt
  obtain ⟨t, run, regs, mem⟩ := btiShape_run _ _ _ _ shape sX (fun q e => by
    unfold btiFault at hb ⊢
    rw [e]
    exact hb)
  exact ⟨t, run, mem, regs⟩

/-- 1. `SB` (`0xD50330FF`): speculation barrier under `FEAT_SB`. -/
theorem sbStep {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.System.Sb.form)
    (enc : IsaWitness.Forms.Impl.Forms.System.Sb.encode () = w)
    (ne : w.extractLsb' 12 20 ≠ eretTop)
    (bt : BranchOk s)
    (hsb : featureAt s.regs .FEAT_SB = true)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    ∃ t, SysPost s t s.regs.gpr s.regs.PSTATE.DIT s.regs.PSTATE.SSBS := by
  obtain ⟨_, _, _, B⟩ := r.start
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  refine sysNoMemCycle r ne sep (fun q => Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex q)
    (fun sF sX drawn d cs hre hcl hcs => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun q => agree_see_rebuild _ q) (fun _ => rfl) (fun _ => rfl)
    s.regs.gpr s.regs.PSTATE.DIT s.regs.PSTATE.SSBS
    (fun _ hp _ => gpr_of_projRegs hp)
    (fun _ _ hP => congrArg (fun p => p.DIT) hP)
    (fun _ _ hP => congrArg (fun p => p.SSBS) hP)
  have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _
    IsaWitness.Forms.Impl.Forms.System.Sb.data rfl w cf () enc
    (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
      IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b
        ((IsaWitness.Forms.Impl.FeatureProgram.wrap .FEAT_SB
          (IsaWitness.Forms.Impl.Forms.System.callBody fun _ => Call.barrier (.Barrier_SB ()))).prog ())))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨true, rfl⟩
        · cases hc2)
    d hcl cs hcs
  obtain ⟨b, hp⟩ := hshape
  rw [hp]
  have hbt := site_bti hS4 IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex B.H hre bt
  have hfeat : featureAt sX.regs .FEAT_SB = true := by unfold featureAt; rw [feat_reach B.H hre]; exact hsb
  exact ⟨_, KitEnvelopeSys.sb_run b sX hbt hfeat, rfl, rfl⟩

/-- 2. `MRS Xt, DIT` (`0xD53B42A0 | Rt`): reads `PSTATE.DIT` into bit 24 of `X[Rt]`. -/
theorem mrsDitStep {s : State} {pc : BitVec 64} {w : BitVec 32} (rt : BitVec 5)
    (r : Ready s pc w)
    (cf : classifyForm w = some Mrs.form)
    (enc : Mrs.encode ⟨1, 3, 4, 2, 5, rt⟩ = w)
    (ne : w.extractLsb' 12 20 ≠ eretTop)
    (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    ∃ t, SysPost s t
      (if rt.toNat < 31 then s.regs.gpr.setIfInBounds rt.toNat (0#39 +++ s.regs.PSTATE.DIT +++ 0#24) else s.regs.gpr)
      s.regs.PSTATE.DIT s.regs.PSTATE.SSBS := by
  obtain ⟨_, _, _, B⟩ := r.start
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  refine sysNoMemCycle r ne sep
    (fun q => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt (0#39 +++ q.PSTATE.DIT +++ 0#24)
      (Register.SEE.set Mrs.form.seeIndex q))
    (fun sF sX drawn d cs hre hcl hcs => ?_)
    (fun q => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> rfl)
    (fun q => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> rfl)
    (fun q => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> rfl)
    (fun q => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> rfl)
    (fun q => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun q _ => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> rfl)
    (fun q => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> exact ⟨rfl, rfl, rfl⟩)
    (fun q => agree_comp (agree_see_rebuild _ q) (fun l hl =>
      IsaWitness.Release.Export.SvebM1b.agree_writeX64 (no_gpr_rebuild l hl) rt _ _ l (by simp)))
    (fun q => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> rfl)
    (fun q => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> rfl)
    (if rt.toNat < 31 then s.regs.gpr.setIfInBounds rt.toNat (0#39 +++ s.regs.PSTATE.DIT +++ 0#24) else s.regs.gpr)
    s.regs.PSTATE.DIT s.regs.PSTATE.SSBS
    (fun sX hp hP => by
      have hg := gpr_of_projRegs hp
      have hd : sX.regs.PSTATE.DIT = s.regs.PSTATE.DIT := congrArg (fun p => p.DIT) hP
      unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
      by_cases hlt : rt.toNat < 31
      · have hne : rt.toNat ≠ 31 := by omega
        simp only [hlt, hne, ↓reduceIte, hd]; change sX.regs.gpr.setIfInBounds rt.toNat _ = _; rw [hg]; rfl
      · have h31 : rt.toNat = 31 := by omega
        simp only [h31, ↓reduceIte]; exact hg)
    (fun sX _ hP => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> exact congrArg (fun p => p.DIT) hP)
    (fun sX _ hP => by unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64; split <;> exact congrArg (fun p => p.SSBS) hP)
  have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ Mrs.data rfl w cf ⟨1, 3, 4, 2, 5, rt⟩ enc
    (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix Mrs.form.seeIndex []
      (Mrs.body b ⟨1, 3, 4, 2, 5, rt⟩))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨true, rfl⟩
        · cases hc2)
    d hcl cs hcs
  obtain ⟨b, hp⟩ := hshape
  rw [hp]
  have hbt := site_bti hS4 Mrs.form.seeIndex B.H hre bt
  have hInv := (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp B.H) hre B.H.memCfg).2.2.2
  exact ⟨_, KitEnvelopeSys.mrs_dit_run rt b sX hbt hInv.1.1.2.1.1.2.1 hInv.1.1.1.1.user.el0,
    (Step.skipState_regs _ _).2, rfl⟩

/-- 3. `MSR DIT, #imm` (`op1 = 3, op2 = 2`): sets `PSTATE.DIT := BitVec.access crm 0`. -/
theorem msrImmDitStep {s : State} {pc : BitVec 64} {w : BitVec 32} (crm : BitVec 4)
    (r : Ready s pc w)
    (cf : classifyForm w = some MsrImmediate.form)
    (enc : MsrImmediate.rawEncode ⟨3, crm, 2⟩ = w)
    (ne : w.extractLsb' 12 20 ≠ eretTop)
    (bt : BranchOk s)
    (hdit : featureAt s.regs .FEAT_DIT = true)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    ∃ t, SysPost s t s.regs.gpr (BitVec.access crm 0) s.regs.PSTATE.SSBS := by
  obtain ⟨_, _, _, B⟩ := r.start
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hok : ∀ a : BitVec 4, MsrImmediate.rawEncode ⟨3, a, 2⟩ ≠ 0xD500405F#32 ∧
      MsrImmediate.rawEncode ⟨3, a, 2⟩ ≠ 0xD500401F#32 := by decide
  let y : MsrImmediate.Fields := ⟨⟨3, crm, 2⟩, hok crm⟩
  refine sysNoMemCycle r ne sep
    (fun q => { Register.SEE.set MsrImmediate.form.seeIndex q with
      PSTATE := { q.PSTATE with DIT := BitVec.access crm 0 } })
    (fun sF sX drawn d cs hre hcl hcs => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun q => agree_comp (agree_see_rebuild _ q) (agree_dit_rebuild _ _))
    (fun _ => rfl) (fun _ => rfl)
    s.regs.gpr (BitVec.access crm 0) s.regs.PSTATE.SSBS
    (fun _ hp _ => gpr_of_projRegs hp)
    (fun _ _ _ => rfl)
    (fun _ _ hP => congrArg (fun p => p.SSBS) hP)
  have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ MsrImmediate.data rfl w cf y enc
    (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix MsrImmediate.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y)))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, MsrImmediate.body, MsrImmediate.routingError, y]⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, MsrImmediate.body, MsrImmediate.routingError, y]⟩
        · cases hc2)
    d hcl cs hcs
  obtain ⟨b, hp⟩ := hshape
  rw [hp]
  have hbt := site_bti hS4 MsrImmediate.form.seeIndex B.H hre bt
  have hInv := (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp B.H) hre B.H.memCfg).2.2.2
  have hfeat : featureAt sX.regs .FEAT_DIT = true := by unfold featureAt; rw [feat_reach B.H hre]; exact hdit
  exact ⟨_, KitEnvelopeSys.msr_imm_dit_run crm (hok crm) b sX hbt hInv.1.1.2.1.1.2.1 hfeat, rfl, rfl⟩

/-- 4. `MSR SSBS, #imm` (`op1 = 3, op2 = 1`): sets `PSTATE.SSBS := BitVec.access crm 0`. -/
theorem msrImmSsbsStep {s : State} {pc : BitVec 64} {w : BitVec 32} (crm : BitVec 4)
    (r : Ready s pc w)
    (cf : classifyForm w = some MsrImmediate.form)
    (enc : MsrImmediate.rawEncode ⟨3, crm, 1⟩ = w)
    (ne : w.extractLsb' 12 20 ≠ eretTop)
    (bt : BranchOk s)
    (hssbs : featureAt s.regs .FEAT_SSBS = true)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    ∃ t, SysPost s t s.regs.gpr s.regs.PSTATE.DIT (BitVec.access crm 0) := by
  obtain ⟨_, _, _, B⟩ := r.start
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hok : ∀ a : BitVec 4, MsrImmediate.rawEncode ⟨3, a, 1⟩ ≠ 0xD500405F#32 ∧
      MsrImmediate.rawEncode ⟨3, a, 1⟩ ≠ 0xD500401F#32 := by decide
  let y : MsrImmediate.Fields := ⟨⟨3, crm, 1⟩, hok crm⟩
  refine sysNoMemCycle r ne sep
    (fun q => { Register.SEE.set MsrImmediate.form.seeIndex q with
      PSTATE := { q.PSTATE with SSBS := BitVec.access crm 0 } })
    (fun sF sX drawn d cs hre hcl hcs => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun q => agree_comp (agree_see_rebuild _ q) (agree_ssbs_rebuild _ _))
    (fun _ => rfl) (fun _ => rfl)
    s.regs.gpr s.regs.PSTATE.DIT (BitVec.access crm 0)
    (fun _ hp _ => gpr_of_projRegs hp)
    (fun _ _ hP => congrArg (fun p => p.DIT) hP)
    (fun _ _ _ => rfl)
  have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ MsrImmediate.data rfl w cf y enc
    (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix MsrImmediate.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (MsrImmediate.complete y)))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨false, by simp [IsaWitness.Forms.Impl.EodCases.caseB, MsrImmediate.body, MsrImmediate.routingError, y]⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨true, by simp [IsaWitness.Forms.Impl.EodCases.caseB, MsrImmediate.body, MsrImmediate.routingError, y]⟩
        · cases hc2)
    d hcl cs hcs
  obtain ⟨b, hp⟩ := hshape
  rw [hp]
  have hbt := site_bti hS4 MsrImmediate.form.seeIndex B.H hre bt
  have hInv := (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp B.H) hre B.H.memCfg).2.2.2
  have hfeat : featureAt sX.regs .FEAT_SSBS = true := by unfold featureAt; rw [feat_reach B.H hre]; exact hssbs
  exact ⟨_, KitEnvelopeSys.msr_imm_ssbs_run crm (hok crm) b sX hbt hInv.1.1.2.1.1.2.1 hfeat, rfl, rfl⟩

/-- 5. `MSR DIT, Xt` (`0xD51B42A0 | Rt`): sets `PSTATE.DIT` from bit 24 of `X[Rt]`. -/
theorem msrDitStep {s : State} {pc : BitVec 64} {w : BitVec 32} (rt : BitVec 5)
    (r : Ready s pc w)
    (cf : classifyForm w = some Msr.form)
    (enc : Msr.encode ⟨1, 3, 4, 2, 5, rt⟩ = w)
    (ne : w.extractLsb' 12 20 ≠ eretTop)
    (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    ∃ t, SysPost s t s.regs.gpr
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s.regs) 24]))
      s.regs.PSTATE.SSBS := by
  obtain ⟨_, _, _, B⟩ := r.start
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  refine sysNoMemCycle r ne sep
    (fun q => { Register.SEE.set Msr.form.seeIndex q with
      PSTATE := { q.PSTATE with
        DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt q) 24]) } })
    (fun sF sX drawn d cs hre hcl hcs => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun q => agree_comp (agree_see_rebuild _ q) (agree_dit_rebuild _ _))
    (fun _ => rfl) (fun _ => rfl)
    s.regs.gpr
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s.regs) 24]))
    s.regs.PSTATE.SSBS
    (fun _ hp _ => gpr_of_projRegs hp)
    (fun sX hp _ => by
      have hg := gpr_of_projRegs hp
      have hrd : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt sX.regs =
          IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s.regs := by
        unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64; split <;> simp [hg]; rfl
      rw [hrd])
    (fun _ _ hP => congrArg (fun p => p.SSBS) hP)
  have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ Msr.data rfl w cf ⟨1, 3, 4, 2, 5, rt⟩ enc
    (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix Msr.form.seeIndex []
      (Msr.body b ⟨1, 3, 4, 2, 5, rt⟩))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨true, rfl⟩
        · cases hc2)
    d hcl cs hcs
  obtain ⟨b, hp⟩ := hshape
  rw [hp]
  have hbt := site_bti hS4 Msr.form.seeIndex B.H hre bt
  have hInv := (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp B.H) hre B.H.memCfg).2.2.2
  exact ⟨_, KitEnvelopeSys.msr_dit_run rt b sX hbt hInv.1.1.2.1.1.2.1 hInv.1.1.1.1.user,
    (Step.skipState_regs _ _).2, rfl⟩

end CertiFFI.Card.Walk
end
