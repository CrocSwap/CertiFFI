/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.SvebNextCfg
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImageDefs

/-! Re-establish the cycle-start environment at a different function
entry. States are at the SEE reset boundary. No execution between the
two states is required. Instruction data are checked separately. -/
open IsaWitness.Release.Export.CycleKeepsUser (agree_emu)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree cfgCarry_of_agree noAlignCheck_of_agree pstate_IL_of_agree pstate_SS_of_agree rLocs rLocs_sub rebuildLocs)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.CycleKeepsUser (agree_nRW agree_tstate answers_unique census_of_agree kmc_of_agree midLocs nonSecure_of_agree secEnc_of_agree)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP userP_det)
open IsaWitness.Release.Export.S3RebuildCfg (CfgCarry)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open IsaWitness.Std.Release
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CycleKeepsUser CycleKeepsUserOk S3RebuildCfg
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu

def Host (s : State) : Prop :=
  Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
  _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1 ∧
  _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1

structure Facts (s : State) : Prop where
  host : Host s
  chip : ChipPremises s
  os : OsMaintainedPremises s
  run : IsaWitness.Release.Export.S3RebuildStart.EntryRun s
  cfgScope : CfgScope s
  emu : ModelEmulatorOff s
  user : userP s
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc s = some acc ∧
    Translate.InScope s s.regs._PC acc c ∧ c.oaBits < 56

namespace Facts

variable {s t : State}

private theorem carry (h : Facts s) : CfgCarry s :=
  ⟨h.os.syncCfg,h.chip.intCfg,h.chip.nonSecure,h.chip.gcsEnRes0,h.chip.ls64Dep,
    h.chip.noMteStoreOnly,h.chip.mte4PAuth2,h.chip.el3SysTrapRes0.2,h.chip.el3SysTrapRes0.1,
    h.os.pmuUserOff,h.os.memCfg.lse2,h.os.memCfg.noMTE2⟩

private theorem ready (h : Facts s) (ha : Agree rebuildLocs s.regs t.regs)
    (hED : t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR)
    (htEL : t.regs.PSTATE.EL = 0#2) (hSEE : Register.SEE.get t.regs < 0) :
    CycleReadyKept t := by
  have hr : Agree rLocs s.regs t.regs := agree_sub rLocs_sub ha
  have hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs s.regs t.regs := agree_sub (by decide) hr
  have hM : Agree midLocs s.regs t.regs := agree_sub (by decide) hr
  have hOff := h.os.debugOff
  have hNS := h.chip.nonSecure
  have hKMC := h.os.software
  have hCyc := h.os.cycleReady
  have hEmu := h.emu
  have hScope := h.cfgScope
  have eF := featureAt_of_agree hS (by decide)
  have hNSt : NonSecureCycle t.regs := nonSecure_of_agree hM hNS
  have hcensus : CensusReady t.regs := census_of_agree hS h.chip.census
  have hKMCt : KernelMaintainedCfg t.regs :=
    kmc_of_agree hM hED.symm hKMC hcensus.encoding.mairEncodings
  have hsync : CycleSynchronousEntryConfig t.regs :=
    syncCfg_of_agree hM (by decide) (by decide) (by decide) h.os.syncCfg
  have hnRW : t.regs.PSTATE.nRW = 0#1 := by rw [← agree_nRW hM (by decide)]; exact h.run.aarch64
  have hNA : featureAt t.regs .FEAT_AA32EL1 = false ∧ featureAt t.regs .FEAT_AA32EL2 = false ∧
      featureAt t.regs .FEAT_AA32EL3 = false :=
    ⟨(eF _).symm.trans h.chip.noAArch32Above.1, (eF _).symm.trans h.chip.noAArch32Above.2.1,
      (eF _).symm.trans h.chip.noAArch32Above.2.2⟩
  have hUserT : Debug.UserCtx t :=
    ⟨htEL, hnRW, hNA, secEnc_of_agree hM h.chip.securityEncoding, (eF _).symm.trans h.chip.aa64el0,
      hcensus.pmuCounters⟩
  have hOffT : Debug.Off t := by
    obtain ⟨wv, hw, hde, tda, st⟩ := hOff.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers s)
    have eB : Exception.edscrB t.regs = Exception.edscrB s.regs := by
      unfold Exception.edscrB
      simp only [Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32, Regs.ref_BitVec_64,
        hED, ← agree_b64' hM .MDCCSR_EL0 (by decide)]
    have e0 := answers_unique hOff.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers s)
    have eO := agree_b64' hM .OSECCR_EL1 (by decide)
    have hecc := IsaWitness.Std.Debug.edeccr_answers t
    rw [show BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32 = 0#32 by
      show BitVec.slice (t.regs.bank_BitVec_64 .OSECCR_EL1) 0 32 = 0#32
      rw [← eO]; exact e0.symm] at hecc
    refine ⟨?_, ⟨⟨Exception.edscrB t.regs, IsaWitness.Std.Debug.edscr_answers t, ?_, ?_, ?_⟩,
      hecc, ?_⟩, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUserT hNSt
      hKMCt, ?_, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUserT hNSt
      hKMCt⟩
    · show _get_MDSCR_EL1_Type_SS (t.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1 ∧
        _get_MDSCR_EL1_Type_MDE (t.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
      rw [← agree_b64' hM .MDSCR_EL1 (by decide)]; exact hOff.mdscr
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
    · show _get_EDECR_Type_RCE (t.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_OSUCE (t.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_SS (t.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_PME (t.regs.bank_BitVec_32 .EDECR) = 0#1
      rw [← agree_b32' hM .EDECR (by decide)]; exact hOff.noHalt.edecr
    · show t.regs.bank_Bool .SPESampleInFlight = false
      rw [← agree_bBool' hM .SPESampleInFlight (by decide)]; exact hOff.speIdle
  obtain ⟨⟨-, -, -, -, -, -, -, -, hpar⟩, -, -⟩ := hsync
  obtain ⟨sa, sb, sc, sd, se⟩ := hScope
  refine ⟨⟨htEL, hnRW, (eF _).symm.trans h.chip.aa64el0, hNA, hpar, hUserT.securityEncoding, hcensus,
    ?_, ?_, ⟨hKMCt, hOffT, ?_, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_, (eF _).symm.trans sc, (eF _).symm.trans sd, ?_⟩,
    ?_⟩
  · exact hSEE
  · rcases h.run.noTx with h | h
    · exact .inl ((eF _).symm.trans h)
    · exact .inr (by rw [← agree_tstate hS (by decide)]; exact h)
  · show (t.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
    rw [← agree_b64' hS .OSECCR_EL1 (by decide)]; exact h.os.catchQuiet
  · show t.regs.«__emulator_termination_opcode» = none
    rw [← agree_emu hS (by decide)]; exact h.os.cycleReady.emulatorOff
  · show t.regs.bank_BitVec_32 .EDESR = 0#32
    rw [← agree_b32' hM .EDESR (by decide)]; exact hCyc.edesrZero
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans sa
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .PMUSERENR_EL0) rfl (by decide)).symm.trans sb
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans se
  · show t.regs.«__emulator_termination_opcode» = none
    rw [← agree_emu hS (by decide)]; exact hEmu

/-- Transport also allows the entry builder to initialize PSTATE.DIT. -/
theorem transferInitSp {sp : BitVec 64} {dit : BitVec 1} {pc : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : Facts s) (regs : t.regs = { s.regs with _PC := pc, gpr := g, SP_EL0 := sp, PSTATE := {s.regs.PSTATE with DIT := dit} })
    (ag : Agree rebuildLocs s.regs t.regs) (mem : TakenInv s t)
    (half : pc.getLsbD 55 = s.regs._PC.getLsbD 55)
    (back : IsaWitness.Release.Export.CodeFetchView.FetchBacked t pc) : Facts t := by
  have ht : t.regs._PC = pc := by rw [regs]
  have hk := ready h ag (by rw [regs]) (by rw [regs]; exact h.run.el0)
    (by rw [regs]; exact h.run.seeClean)
  have hc := cfgCarry_of_agree ag h.carry
  have he : BttNotReset t.regs := by rw [regs]; exact h.run.hnoReset
  have hz : CycleExecReady t :=
    ⟨⟨hk.ready.cfg.debugOff,
      ⟨hk.ready.el0,hk.ready.aarch64,hk.ready.noAArch32Above,hk.ready.securityEncoding,
        hk.ready.aa64el0,hk.ready.census.pmuCounters⟩,hk.ready.cfg.cycleReady,he⟩,hc.nonSecure⟩
  obtain ⟨c,acc,_,scope,small⟩ := h.cfg0
  have cfg : Translate.cfgAt t t.regs._PC = some c := by
    rw [ht,cfgAt_of_agree ag,SvebViewKeep.cfgAt_sameHalf s _ _ half]
    exact scope.cfg
  obtain ⟨acc',fetch,sc⟩ := IsaWitness.Release.Export.SvebM1b.fetchScopeAt hz cfg (by rw [← ht] at back; exact back c cfg)
  obtain ⟨regime,_,_⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree scope.cfg ag
  have host : Host t :=
    ⟨regime.trans h.host.1,by rw [regs]; exact h.host.2.1,by rw [regs]; exact h.host.2.2⟩
  have little := IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree ag
    ⟨h.run.el0,h.run.aarch64,h.chip.noAArch32Above,h.chip.aa64el0⟩
    ⟨hk.ready.el0,hk.ready.aarch64,hk.ready.noAArch32Above,hk.ready.aa64el0⟩
    h.os.dataBacked.littleEndian
  have data := IsaWitness.Release.Export.S3RebuildMem.dataBacked_of_taken h.os.dataBacked (cfgAt_of_agree ag) mem little
  have mc : Mem.Store.MemPremises t :=
    ⟨hc.lse2,hc.noMTE2,noAlignCheck_of_agree ag h.run.el0 h.chip.noAArch32Above
      ⟨0,h.os.dataBacked.cfg 0⟩ h.os.memCfg.noAlignCheck⟩
  exact ⟨host,⟨hk.ready.aa64el0,hk.ready.noAArch32Above,hk.ready.implementationParameters,
    hk.ready.securityEncoding,hk.ready.census,hc.intCfg,hc.nonSecure,hc.gcsEnRes0,
    hc.ls64Dep,hc.noMteStoreOnly,hc.mte4PAuth2,⟨hc.esm,hc.pien⟩⟩,
    ⟨hk.ready.cfg.software,hk.ready.cfg.debugOff,hk.ready.cfg.catchQuiet,hk.ready.cfg.cycleReady,
      hc.syncCfg,mc,hc.pmuUserOff,(pstate_SS_of_agree ag).symm.trans h.os.noStep,data⟩,
    ⟨hk.ready.el0,hk.ready.aarch64,hk.ready.seeClean,hk.ready.noTx,he,
      (pstate_IL_of_agree ag).symm.trans h.run.hnoIllegal⟩,hk.scope,hk.emuOff,
    userP_det _ _ (agree_sub IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub ag) h.user,
    c,acc',fetch,sc,small⟩

/-- Transport also allows the entry builder to initialize PSTATE.DIT. -/
theorem transferInit {dit : BitVec 1} {pc : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : Facts s) (regs : t.regs = { s.regs with _PC := pc, gpr := g, PSTATE := {s.regs.PSTATE with DIT := dit} })
    (ag : Agree rebuildLocs s.regs t.regs) (mem : TakenInv s t)
    (half : pc.getLsbD 55 = s.regs._PC.getLsbD 55)
    (back : IsaWitness.Release.Export.CodeFetchView.FetchBacked t pc) : Facts t :=
  h.transferInitSp (sp := s.regs.SP_EL0) (pc := pc) (g := g) (dit := dit) regs ag mem half back

/-- PC and GPRs can change freely. Memory edits must preserve the
translation and RAM invariants. The new fetch must have backed descriptor
reads in the same address half as the old fetch. -/
theorem transfer {pc : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : Facts s) (regs : t.regs = { s.regs with _PC := pc, gpr := g })
    (ag : Agree rebuildLocs s.regs t.regs) (mem : TakenInv s t)
    (half : pc.getLsbD 55 = s.regs._PC.getLsbD 55)
    (back : IsaWitness.Release.Export.CodeFetchView.FetchBacked t pc) : Facts t :=
  h.transferInit (pc := pc) (g := g) (dit := s.regs.PSTATE.DIT) regs ag mem half back

end Facts
end CertiFFI.Card.Entry
end
