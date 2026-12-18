/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
public import IsaWitness.Cycle.Export.InstrFrameCycleSplitPL
public import CertiFFI.Card.Rules.Cycle.Export.ProgramRunUserSplitPL
public import CertiFFI.Card.Rules.Cycle.Export.ProgramRunUserSplitP
/-!
# M1a (P5-6b, D1746, D-NIGHT-1216, D1772.1 E1): `CycleKeepsUserSplitPL`

`cycleKeepsUserSplitPL : CycleKeepsUserSplitPL fullInventory @LandScopeQ357S @LandScopeQ357S userP
userPcall cfgLocs avoidLocs`, with every model fact from the exports.

- `userP` (cycle to cycle, `cfgLocs`-determined): the debug counts are chosen; no transaction.
- `userPcall` (call sites, never assumed): `userP`, the census, `Debug.Off`, `Debug.UserCtx`,
  `ExecFrame`, `NonSecureCycle` and `KernelMaintainedCfg`. This is what the exception kinds'
  frames take (sve-c). It holds at every reach's executing state `sX` (S3's `ExecW sX sX`; `userP`
  and the census by the reach frame on `cfgLocs`), and it is determined by
  `avoidLocs = cfgLocs ++ midLocs ++ ctxLocs` (`userPcall_det`), so the program frame carries it
  to every call site. `PSTATE.EL` is in `avoidLocs`: the call frames keep it, and `FormAvoidsOkPL`
  asks each register update (not the declared `userLocs`, which over-approximate) to avoid it.
- The call-site scope is the run scope (`Scall = S = @LandScopeQ357S`).
- The cycle frame stays on `cfgLocs` (`cycle_agree_splitPL`); `avoidLocs` is only the program frame.
- `cycleKeepsUserSplitP` and `cycleKeepsUserSplit` follow by `cycleKeepsUserSplitP_of_PL` and
  `cycleKeepsUserSplit_of_P`.
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
set_option autoImplicit false

open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

/-- The call-site locations beyond `cfgLocs` and `midLocs`. -/
def ctxLocs : List Loc := [.bBitVec_32 ._EDSCR, .field .«__ThisInstrEnc», .pstate .EL]

/-- The program frame list. -/
def avoidLocs : List Loc := cfgLocs ++ midLocs ++ ctxLocs

theorem agree_EL {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.pstate .EL ∈ ls) : r.PSTATE.EL = r'.PSTATE.EL := by
  have := congrArg (fun q : Regs => q.PSTATE.EL) (h _ hm)
  simpa [Loc.copy, PField.set, PField.get] using this

theorem agree_enc {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.field .«__ThisInstrEnc» ∈ ls) : r.«__ThisInstrEnc» = r'.«__ThisInstrEnc» := by
  have := congrArg (fun q : Regs => q.«__ThisInstrEnc») (h _ hm); simpa [Loc.copy] using this

/-- The call-site precondition. -/
def userPcall (s : State) : Prop :=
  userP s ∧ CensusReady s.regs ∧ Debug.Off s ∧ Debug.UserCtx s ∧ ExecFrame s.regs ∧
    NonSecureCycle s.regs ∧ KernelMaintainedCfg s.regs

section Det
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem userPcall_det : PDetermined userPcall avoidLocs := by
  intro a b h ⟨hp, hc, hOff, hUser, hEF, hNS, hKMC⟩
  have hS : Agree cfgLocs a.regs b.regs := agree_sub (by decide) h
  have hM : Agree midLocs a.regs b.regs := agree_sub (by decide) h
  have hED : a.regs.bank_BitVec_32 ._EDSCR = b.regs.bank_BitVec_32 ._EDSCR :=
    agree_b32' h ._EDSCR (by decide)
  have eF := featureAt_of_agree hS (by decide)
  have hcensus : CensusReady b.regs := census_of_agree hS hc
  have hNSt : NonSecureCycle b.regs := nonSecure_of_agree hM hNS
  have hKMCt : KernelMaintainedCfg b.regs :=
    kmc_of_agree hM hED hKMC hcensus.encoding.mairEncodings
  have htEL : b.regs.PSTATE.EL = 0#2 := by rw [← agree_EL h (by decide)]; exact hUser.el0
  have hnRW : b.regs.PSTATE.nRW = 0#1 := by rw [← agree_nRW hM (by decide)]; exact hUser.aarch64
  have hNA : featureAt b.regs .FEAT_AA32EL1 = false ∧ featureAt b.regs .FEAT_AA32EL2 = false ∧
      featureAt b.regs .FEAT_AA32EL3 = false :=
    ⟨(eF _).symm.trans hUser.noAArch32Above.1, (eF _).symm.trans hUser.noAArch32Above.2.1,
      (eF _).symm.trans hUser.noAArch32Above.2.2⟩
  have hUserT : Debug.UserCtx b :=
    ⟨htEL, hnRW, hNA, secEnc_of_agree hM hUser.securityEncoding, (eF _).symm.trans hUser.aa64el0,
      hcensus.pmuCounters⟩
  have hOffT : Debug.Off b := by
    obtain ⟨wv, hw, hde, tda, st⟩ := hOff.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers a)
    have eB : Exception.edscrB b.regs = Exception.edscrB a.regs := by
      unfold Exception.edscrB
      simp only [Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32, Regs.ref_BitVec_64,
        hED, ← agree_b64' hM .MDCCSR_EL0 (by decide)]
    have e0 := answers_unique hOff.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers a)
    have eO := agree_b64' hM .OSECCR_EL1 (by decide)
    have hecc := IsaWitness.Std.Debug.edeccr_answers b
    rw [show BitVec.slice (Register.OSECCR_EL1.get b.regs) 0 32 = 0#32 by
      show BitVec.slice (b.regs.bank_BitVec_64 .OSECCR_EL1) 0 32 = 0#32
      rw [← eO]; exact e0.symm] at hecc
    refine ⟨?_, ⟨⟨Exception.edscrB b.regs, IsaWitness.Std.Debug.edscr_answers b, ?_, ?_, ?_⟩,
      hecc, ?_⟩, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUserT hNSt
      hKMCt, ?_, IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUserT hNSt
      hKMCt⟩
    · show _get_MDSCR_EL1_Type_SS (b.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1 ∧
        _get_MDSCR_EL1_Type_MDE (b.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
      rw [← agree_b64' hM .MDSCR_EL1 (by decide)]; exact hOff.mdscr
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
    · show _get_EDECR_Type_RCE (b.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_OSUCE (b.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_SS (b.regs.bank_BitVec_32 .EDECR) = 0#1 ∧
        _get_EDECR_Type_PME (b.regs.bank_BitVec_32 .EDECR) = 0#1
      rw [← agree_b32' hM .EDECR (by decide)]; exact hOff.noHalt.edecr
    · show b.regs.bank_Bool .SPESampleInFlight = false
      rw [← agree_bBool' hM .SPESampleInFlight (by decide)]; exact hOff.speIdle
  have hEFt : ExecFrame b.regs := by
    refine ⟨syncCfg_of_agree hM (by decide) (by decide) (by decide) hEF.1, ?_⟩
    unfold ThisInstrA64
    rw [← agree_enc h (by decide)]; exact hEF.2
  exact ⟨userP_det a b hS hp, hcensus, hOffT, hUserT, hEFt, hNSt, hKMCt⟩

end Det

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

omit hPmu hUE hSE [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] [IsaWitness.ModelIface.Step.StepFacts] in
/-- `userPcall` at every reach's executing state: S3's `ExecW sX sX`, and the reach frame on
`cfgLocs` for `userP` and the census. -/
theorem userPcall_at_exec (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon inv s c acc) (hK : CycleReadyKept s) (hP : userP s) :
    ∀ sF sX drawn w, ReachExec s sF sX drawn w → userPcall sX := by
  intro sF sX drawn w reach
  have a1 : Agree cfgLocs s.regs sX.regs :=
    reachExec_agree cfgLocs_reach hS4 (fetchHyp_of_s3 H) reach
  obtain ⟨⟨⟨⟨hOff, hUser, -, -⟩, hNS⟩, hEF, hKMC, -, -, -⟩, -⟩ :=
    (hF.reachExec_execInv H reach).1
  exact ⟨userP_det _ _ a1 hP, census_of_agree a1 hK.1.census, hOff, hUser, hEF, hNS, hKMC⟩

/-- **M1a (P5-6b), generic in the model facts.** -/
theorem cycleKeepsSplit_gen (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    CycleKeepsUserSplitPL canon @LandScopeQ357S @LandScopeQ357S userP userPcall cfgLocs
      avoidLocs := by
  intro real _ _ inv s c acc t w sF H hcs hWR hRS hRT hfetch hav hK hP hcyc
  have hS0 : Agree cfgLocs (seeReset s).regs t.regs :=
    cycle_agree_splitPL cfgLocs_reach cfgLocs_end (by decide) userPcall_det hS4 H hcs hWR hRS hRS
      hRT (userPcall_at_exec hS4 H hK hP) hfetch hav hcyc
  exact ⟨keeps_of_agree H hcs hWR hRS hK hcyc hS0,
    userP_det _ _ (agree_comp hS0 (agree_seeReset (by decide) t)) hP⟩

end Main

/-- **M1a (P5-6b, D1746, D-NIGHT-1216, D1772.1 E1).** A user cycle (from the D306 SEE reset)
whose fetched word's forms meet `FormAvoidsOkPL @LandScopeQ357S userPcall` over `avoidLocs` keeps
`CycleReadyKept` and `userP` at the next SEE reset, with every model fact from the exports. -/
theorem cycleKeepsUserSplitPL :
    CycleKeepsUserSplitPL IsaWitness.Release.Export.FormInventory.fullInventory @LandScopeQ357S
      @LandScopeQ357S userP userPcall cfgLocs avoidLocs :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  cycleKeepsSplit_gen IsaWitness.Export.S4.s4_fetchInstr

/-- The `FormAvoidsOkP` form, from `cycleKeepsUserSplitPL`. -/
theorem cycleKeepsUserSplitP :
    CycleKeepsUserSplitP IsaWitness.Release.Export.FormInventory.fullInventory @LandScopeQ357S
      @LandScopeQ357S userP userPcall cfgLocs avoidLocs :=
  cycleKeepsUserSplitP_of_PL cycleKeepsUserSplitPL

/-- The `FormAvoidsOk` form, from `cycleKeepsUserSplitP`. -/
theorem cycleKeepsUserSplit :
    CycleKeepsUserSplit IsaWitness.Release.Export.FormInventory.fullInventory @LandScopeQ357S
      @LandScopeQ357S userP userPcall cfgLocs avoidLocs :=
  cycleKeepsUserSplit_of_P cycleKeepsUserSplitP

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
