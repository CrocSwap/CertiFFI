/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorStep
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResumeJoin
public import CertiFFI.Card.Interrupt.Entry.Interrupted.ReturnList
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet

/-! The comparator's running state holds again after the kernel ran and returned, at any of its
instructions. -/

open IsaWitness.Release.Export.CycleKeepsUser (agree_emu)
open IsaWitness.Release.Export.S3RebuildCfg (cfgCarry_of_agree cfgCarry_of_hyp)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open hI0 modelFacts_Model_Regime modelFacts_Model_SimdAccess)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP_det)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Open_Translate_IgpCongr arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open S3Rebuild S3RebuildCfg IsaWitness.Release.Export.S3RebuildCfg.CfgCarry CycleKeepsUser CycleKeepsUserSplitPL
open CycleKeepsUserSplitPT IsaWitness.Release.Export.SveV1Closed S3RebuildStart CycleKeepsUserOk SvebM1b
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000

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

variable {base a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {g : Rs} {k : Nat} {entry s t : State}

theorem Running.returned (line : Running base a0 a1 a2 a3 b0 b1 b2 b3 g k s) (hk : k < 35)
    (pc : s.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (h : Returned s t) (p : MachineProfile entry t) :
    Running base a0 a1 a2 a3 b0 b1 b2 b3 g k t := by
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I0 hI0 Words.invNoLs64
    a0 a1 a2 a3 b0 b1 b2 b3 k s line.1.2
  have small : ∀ d, cfgAt (seeReset s) (seeReset s).regs._PC = some d → d.oaBits < 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, small, _⟩ := line.1.2
    exact small
  obtain ⟨code, rdd, left, right, pa, pb, walks, top⟩ := line.2
  have H : Returned (seeReset s) (seeReset t) := h.reset
  have ag := H.rebuild
  have cf := H.cfg
  have mm := H.mem
  have mo := H.memo
  have rdy := p.early.ready
  have el : s.regs.PSTATE.EL = 0#2 := h.el.symm.trans rdy.el0
  obtain ⟨pcs, gpr, bt⟩ := el0_regs_of_userSide el rdy.el0 (congrArg (·.regs) h.side)
  have hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs (seeReset s).regs (seeReset t).regs :=
    fun l hl => ag l (IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub l hl)
  have eS := featureAt_of_agree hS (by decide)
  have hc := cfgCarry_of_agree ag (cfgCarry_of_hyp B.H)
  have hin : InScope (seeReset s) (seeReset s).regs._PC acc c := by cases B.H.tr <;> assumption
  have pcr : (seeReset t).regs._PC = (seeReset s).regs._PC := pcs
  have cfgT : cfgAt (seeReset t) (seeReset t).regs._PC = some c := by rw [cf, pcr]; exact hin.cfg
  have byte : ∀ v, el0ReadByte? (seeReset t) v = el0ReadByte? (seeReset s) v := by
    intro v; simp only [el0ReadByte?, cf, mo, mm]
  have fetches : ∀ v, el0FetchPA? (seeReset t) v = el0FetchPA? (seeReset s) v := by
    intro v; simp only [el0FetchPA?, cf, mo]
  have leaf : ∀ v, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) v →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t) v := by
    intro v n d hd l a x y eq
    rw [cf] at hd
    rw [mo] at eq
    exact n d hd l a x y eq
  have walks' : FetchBacked base (seeReset t) := by
    intro j hj d hd
    rw [cf] at hd
    rw [mo, mm]
    exact walks j hj d hd
  have rdd' : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset t) := by
    intro x y d pa hd hx
    rw [cf] at hd
    have rx : el0ReadPA? (seeReset t) x = el0ReadPA? (seeReset s) x := by
      unfold el0ReadPA?; rw [cf, mo]
    rw [rx] at hx
    rw [mo]
    exact rdd x y d pa hd hx
  have view : XView base g.x0 g.x1 a0 a1 a2 a3 b0 b1 b2 b3 t := by
    refine ⟨fun j hj => ?_, rdd',
      fun i hi => ⟨(byte _).trans (left i hi).1, leaf _ (left i hi).2⟩,
      fun i hi => ⟨(byte _).trans (right i hi).1, leaf _ (right i hi).2⟩, pa, pb, walks', top⟩
    simpa only [IsaWitness.Release.Export.CodeFetchView.CodeAtPC, byte, fetches] using code j hj
  have ce : CycleExecReady (seeReset t) :=
    ⟨⟨rdy.cfg.debugOff,
      ⟨rdy.el0, rdy.aarch64, rdy.noAArch32Above, rdy.securityEncoding, rdy.aa64el0,
       rdy.census.pmuCounters⟩, rdy.cfg.cycleReady, p.early.noReset⟩, hc.nonSecure⟩
  have at' : (seeReset t).regs._PC = base + BitVec.ofNat 64 (4 * k) := pcs.trans pc
  obtain ⟨acc', fetch, scope⟩ := fetchScopeAt ce cfgT (by
    have b := walks' k hk c
    rw [← at'] at b
    exact b cfgT)
  obtain ⟨sa, sb, sc, sd, se⟩ := B.hK.scope
  refine ⟨card_resumeInv I0 hI0 Words.invNoLs64 CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr
    CT0WF.primNoSee (CT0WF.canon_seeClean I0 hI0) (CT0WF.canon_drawsSafe I0 hI0 Rat)
    a0 a1 a2 a3 b0 b1 b2 b3 base g Words.invNoLs64_sub Words.invNoLs64_of_full k hk s t line.1 pc
    pcs gpr bt view
    ⟨rdy.aa64el0, rdy.noAArch32Above, rdy.implementationParameters, rdy.securityEncoding,
      rdy.census, hc.intCfg, hc.nonSecure, hc.gcsEnRes0, hc.ls64Dep, hc.noMteStoreOnly,
      hc.mte4PAuth2, ⟨hc.esm, hc.pien⟩⟩
    ⟨rdy.cfg.software, rdy.cfg.debugOff, rdy.cfg.catchQuiet, rdy.cfg.cycleReady, hc.syncCfg,
      p.memory, hc.pmuUserOff, p.early.noStep, p.backing⟩
    ⟨rdy.el0, rdy.aarch64, rdy.seeClean, rdy.noTx, p.early.noReset, p.early.legal⟩
    ⟨?_, ?_, (eS _).symm.trans sc, (eS _).symm.trans sd, ?_⟩ ?_ (userP_det _ _ hS B.hP)
    (fun _ f hf => Words.invNoLs64_ls64 f hf)
    ⟨c, acc', fetch, scope, small c hin.cfg⟩ H.next, view⟩
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans sa
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .PMUSERENR_EL0) rfl (by decide)).symm.trans sb
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans se
  · show (seeReset t).regs.«__emulator_termination_opcode» = none
    rw [← agree_emu hS (by decide)]; exact B.hK.emuOff

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
end
