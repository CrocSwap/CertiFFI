/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import IsaWitness.Cycle.Export.InstrFrameCycleOk
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUserOk
/-!
# M1a (P5, D1746 option 1 + 2b): `CycleKeepsUserOk`

`cycleKeepsUserOk : CycleKeepsUserOk fullInventory @LandScopeQ357S userP cfgLocs`, with every
model fact from the exports. It is `cycleKeepsUser`'s proof with the cycle frame `cycle_agree_P`
(`FormAvoidsOk`'s per-call frames under the call-site precondition `userP`) in place of
`cycle_agree`.

`userP`: the three debug-resource counts are chosen (`≠ -1`, so the lazy draws in
`C27cEnsureDebugConfig` do not run on a call's normal path) and no transaction is open (TME absent
or `TSTATE.depth = 0`). It reads only `cfgLocs` (`userP_det`), so the frame carries it to every call
site and to the next reset.
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
set_option autoImplicit false

open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

/-- The call-site precondition: the debug-resource counts are chosen; no transaction is open. -/
def userP (s : State) : Prop :=
  (s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1 ∧ s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1 ∧
    s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) ∧
  (featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0)

theorem userP_det : PDetermined userP cfgLocs := by
  intro a b h ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← agree_bInt' h .NUM_BREAKPOINTS (by decide)]; exact h1
  · rw [← agree_bInt' h .NUM_WATCHPOINTS (by decide)]; exact h2
  · rw [← agree_bInt' h .«__num_ctx_breakpoints» (by decide)]; exact h3
  · rcases h4 with h4 | h4
    · exact .inl ((featureAt_of_agree h (by decide) _).symm.trans h4)
    · exact .inr (by rw [← agree_tstate h (by decide)]; exact h4)

section Main
variable [hPmu : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [hUE : IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] [IsaWitness.ModelIface.Step.StepFacts]


omit [IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts] [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] in
/-- `cycleKeepsUser`'s conclusion from the cycle frame on `cfgLocs`. -/
theorem keeps_of_agree {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {t : State} (H : S3HypFullG canon inv (seeReset s) c acc) (hcs : CfgScope (seeReset s))
    (hWR : WitnessedRetry inv (seeReset s) c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv (seeReset s)) (hK : CycleReadyKept (seeReset s))
    (hcyc : UserCycle real inv s t) (hS0 : Agree cfgLocs (seeReset s).regs t.regs) :
    CycleReadyKept (seeReset t) := by
  obtain ⟨hrun, hout, hnoexc, htEL0⟩ := hcyc
  obtain ⟨sX, sMid, hW, hM0, hED0⟩ := mid_facts H hcs hWR hRS hrun hout hnoexc
  have hS : Agree cfgLocs (seeReset s).regs (seeReset t).regs :=
    agree_comp hS0 (agree_seeReset (by decide) t)
  have hM : Agree midLocs sMid.regs (seeReset t).regs :=
    agree_comp hM0 (agree_seeReset (by decide) t)
  have hED : (seeReset t).regs.bank_BitVec_32 ._EDSCR = sMid.regs.bank_BitVec_32 ._EDSCR := hED0
  have htEL : (seeReset t).regs.PSTATE.EL = 0#2 := htEL0
  have hSEE : Register.SEE.get (seeReset t).regs < 0 := by
    show (Register.SEE.set (-1) t.regs).bank_Int .SEE < 0
    simp [Register.SEE, Regs.ref_Int_set, RegMap.set]
  clear hS0 hM0 hED0 htEL0 hrun hout hnoexc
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
        hED, ← agree_b64' hM .MDCCSR_EL0 (by decide)]
    have e0 := answers_unique hOff.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers sMid)
    have eO := agree_b64' hM .OSECCR_EL1 (by decide)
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
      rw [← agree_b64' hM .MDSCR_EL1 (by decide)]; exact hOff.mdscr
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
    · show _get_EDECR_Type_RCE (u.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_OSUCE (u.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_SS (u.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_PME (u.regs.bank_BitVec_32 .EDECR) = 0#1
      rw [← agree_b32' hM .EDECR (by decide)]; exact hOff.noHalt.edecr
    · show u.regs.bank_Bool .SPESampleInFlight = false
      rw [← agree_bBool' hM .SPESampleInFlight (by decide)]; exact hOff.speIdle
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
    rw [← agree_b64' hS .OSECCR_EL1 (by decide)]; exact hU.cfg.catchQuiet
  · show u.regs.«__emulator_termination_opcode» = none
    rw [← agree_emu hS (by decide)]; exact hU.cfg.cycleReady.emulatorOff
  · show u.regs.bank_BitVec_32 .EDESR = 0#32
    rw [← agree_b32' hM .EDESR (by decide)]; exact hCyc.edesrZero
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans sa
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .PMUSERENR_EL0) rfl (by decide)).symm.trans sb
  · exact (Atom.holds_of_agree hS _ (l := .bBitVec_64 .MDSCR_EL1) rfl (by decide)).symm.trans se
  · show u.regs.«__emulator_termination_opcode» = none
    rw [← agree_emu hS (by decide)]; exact hEmu

/-- **M1a (P5, option 1 + 2b), generic in the model facts.** -/
theorem cycleKeepsOk_gen (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    CertiFFI.Card.Rules.Std.Cycle.CycleKeepsUserOk canon @LandScopeQ357S userP cfgLocs := by
  intro real _ _ inv s c acc t w sF H hcs hWR hRS hRT hfetch hav hK hP hcyc
  have hS0 : Agree cfgLocs (seeReset s).regs t.regs :=
    cycle_agree_P cfgLocs_reach cfgLocs_end userP_det hS4 H hcs hWR hRS hRS hRT hfetch hav hP hcyc
  exact ⟨keeps_of_agree H hcs hWR hRS hK hcyc hS0,
    userP_det _ _ (agree_comp hS0 (agree_seeReset (by decide) t)) hP⟩

end Main

/-- **M1a (P5, D1746 option 1 + 2b).** A user cycle (from the D306 SEE reset) whose fetched word's
forms meet `FormAvoidsOk @LandScopeQ357S userP cfgLocs` keeps `CycleReadyKept` and `userP` at the
next SEE reset, with every model fact from the exports (no open hypothesis). -/
theorem cycleKeepsUserOk :
    CertiFFI.Card.Rules.Std.Cycle.CycleKeepsUserOk IsaWitness.Release.Export.FormInventory.fullInventory
      @LandScopeQ357S userP
      cfgLocs :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  cycleKeepsOk_gen IsaWitness.Export.S4.s4_fetchInstr

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
