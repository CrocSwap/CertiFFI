/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserDefs
import CertiFFI.Card.Rules.Release.Export.HostRegime
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Execution.Release.Export.Retry
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrame
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.CfgLocs
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.UserEndFrame
public import IsaWitness.ModelIface.Step.Export.S3SyncEnd
public import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
/-!
# M1a (P5): a user cycle keeps `CycleReadyKept` (Doug D1746, D306)

`cycleKeepsUser : CycleKeepsUser fullInventory @LandScopeQ357S keepLocs`, with every model fact
instantiated from the exports (`fullInventory` is the card's `s3Canon` table, as in the other
Release exports; `SEE ∉ keepLocs`).

The cycle runs from `s0 = seeReset s` to `t`; `CycleReadyKept (seeReset t)` comes from four
sources:
- after the program (`sMid`), S3's `ExecW` gives `StepReady`, `NonSecureCycle`,
  `KernelMaintainedCfg` and the synchronous-entry configuration. They carry to `t` by the end
  frame (`endAgree` / `endAgree_taken`), with `EDSCR` kept by `S3SyncEnd.pmu_edscr` and
  `userEnd`'s frame;
- at the cycle start (`s0`), `CycleReadyKept s0` gives the census, `noTx`,
  `CatchQuiet`, `CfgScope` and the emulator opcode. They carry to `t` on `keepLocs` by
  `cycle_agree`;
- `Debug.Off` is rebuilt from registers (`speOff_of_regs`, `brbeOff_of_regs`, `edscr_answers`).
  From `ExecW` at `sMid` come `Off sMid` (the EDSCR HDE/TDA/STATUS bits, via `Answers` uniqueness
  against `edscr_answers sMid`; the EDECCR value likewise), `UserCtx`, `CycleReady`,
  `NonSecureCycle` and `KernelMaintainedCfg`; the frame (`midLocs`, `EDSCR`) carries the registers
  they read to the reset state;
- the reset changes only `SEE` (`seeSet_restore`), and gives `seeClean`.
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
set_option autoImplicit false

open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

/-! ## Register facts -/

theorem answers_unique {α : Type} {p : SailM α} {s : State} {v v' : α}
    (h : Debug.Answers p s v) (h' : Debug.Answers p s v') : v = v' := by
  obtain ⟨u, hu, -⟩ := h s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u', hu', -⟩ := h' s ⟨rfl, rfl, rfl, rfl⟩
  rw [hu] at hu'
  cases hu'
  rfl

theorem agree_tstate {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.field .TSTATE ∈ ls) : r.TSTATE = r'.TSTATE := by
  have := congrArg (fun q : Regs => q.TSTATE) (h _ hm); simpa [Loc.copy] using this

theorem agree_emu {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.field .«__emulator_termination_opcode» ∈ ls) :
    r.«__emulator_termination_opcode» = r'.«__emulator_termination_opcode» := by
  have := congrArg (fun q : Regs => q.«__emulator_termination_opcode») (h _ hm)
  simpa [Loc.copy] using this

theorem agree_nRW {ls : List Loc} {r r' : Regs} (h : Agree ls r r')
    (hm : Loc.pstate .nRW ∈ ls) : r.PSTATE.nRW = r'.PSTATE.nRW := by
  have := congrArg (fun q : Regs => q.PSTATE.nRW) (h _ hm)
  simpa [Loc.copy, PField.set, PField.get] using this

theorem seeSet_restore (k : Int) (r : Regs) :
    Footprint.restore [.bInt .SEE] r (Register.SEE.set k r) = r := by
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.SEE, Regs.ref_Int]
  have h : (r.bank_Int.set .SEE k).set .SEE (r.bank_Int .SEE) = r.bank_Int := by
    funext x; by_cases hx : x = .SEE <;> simp [RegMap.set, hx]
  rw [h]

/-- The reset keeps every location other than `SEE`. -/
theorem agree_seeReset [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {ls : List Loc} (hls : ∀ l ∈ ls, (Loc.bInt .SEE).overlaps l = false)
    (t : State) : Agree ls t.regs (seeReset t).regs :=
  agree_of_singletons fun l hl =>
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
      (seeSet_restore (-1) t.regs) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact hls l hl)

/-- Agreement composes through a middle state. -/
theorem agree_comp [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] {ls : List Loc}
    {a b c : Regs} (h1 : Agree ls a b) (h2 : Agree ls b c) :
    Agree ls a c :=
  agree_of_singletons fun l hl => agree_trans (fun l' hl' => by
    rw [List.mem_singleton] at hl'; subst hl'; exact h1 l' hl)
    (fun l' hl' => by rw [List.mem_singleton] at hl'; subst hl'; exact h2 l' hl)

theorem keepLocs_reach : ∀ l ∈ keepLocs, ∀ x ∈ prefixFp ++ fetchFp ++
    IsaWitness.ModelIface.Step.S3ExecChain.userMidFp, x.overlaps l = false := by
  decide +kernel

theorem keepLocs_end : ∀ l ∈ keepLocs, ∀ x ∈ endFp, x.overlaps l = false := by
  decide +kernel

/-- The census carries over registers that agree on `keepLocs`. -/
theorem census_of_agree {r r' : Regs} (h : Agree keepLocs r r') (hc : CensusReady r) :
    CensusReady r' := by
  have eF := featureAt_of_agree h (by decide)
  have eNB := agree_bInt' h .NUM_BREAKPOINTS (by decide)
  have eNW := agree_bInt' h .NUM_WATCHPOINTS (by decide)
  have eNC := agree_bInt' h .«__num_ctx_breakpoints» (by decide)
  have eNP := agree_bInt' h .NUM_PMU_COUNTERS (by decide)
  have ePA := agree_bInt' h .«__supported_pa_size» (by decide)
  have eDZ := agree_b64' h .DCZID_EL0 (by decide)
  have eBR := agree_b64' h .BRBIDR0_EL1 (by decide)
  have eM1 := agree_b64' h .MAIR_EL1 (by decide)
  have eM2 := agree_b64' h .MAIR_EL2 (by decide)
  have eGP := agree_b64' h .GPCCR_EL3 (by decide)
  obtain ⟨d, p, pa, z, b, rm, ⟨e1, e2, e3, e4⟩⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold DebugResourcesWellFormed debugCountLimit at d ⊢
    simp only [Register.NUM_BREAKPOINTS, Register.NUM_WATCHPOINTS,
      Register.«__num_ctx_breakpoints», Regs.ref_Int, ← eNB, ← eNW, ← eNC, ← eF] at d ⊢
    exact d
  · unfold PmuCountersWellFormed at p ⊢
    simp only [Register.NUM_PMU_COUNTERS, Regs.ref_Int, ← eNP] at p ⊢; exact p
  · unfold PAMaxWellFormed at pa ⊢
    simp only [Register.«__supported_pa_size», Regs.ref_Int, ← ePA] at pa ⊢; exact pa
  · unfold ZeroBlockWellFormed at z ⊢
    simp only [Register.DCZID_EL0, Regs.ref_BitVec_64, ← eDZ, ← eF] at z ⊢; exact z
  · unfold BrbeRecordsWellFormed at b ⊢
    simp only [Register.BRBIDR0_EL1, Regs.ref_BitVec_64, ← eBR, ← eF] at b ⊢; exact b
  · unfold RmeDependencies at rm ⊢; simp only [← eF] at rm ⊢; exact rm
  · unfold Res0WalkWellFormed at e1 ⊢; simp only [← eF] at e1 ⊢; exact e1
  · exact HostRegime.mair_congr e2 (agree_features' h (by decide)).symm
      (agree_b64' h .SCR_EL3 (by decide)).symm (agree_b64' h .HCR_EL2 (by decide)).symm
      (agree_b32' h .SCR (by decide)).symm eM1.symm eM2.symm
  · unfold GptConfigWellFormed at e3 ⊢
    simp only [Register.GPCCR_EL3, Regs.ref_BitVec_64, ← eGP, ← eF] at e3 ⊢; exact e3
  · unfold RealmEL2 at e4 ⊢; simp only [← eF] at e4 ⊢; exact e4

theorem midLocs_end : ∀ l ∈ midLocs, ∀ x ∈ endFp, x.overlaps l = false := by
  decide +kernel

theorem secEnc_of_agree {r r' : Regs} (h : Agree midLocs r r') (hc : SecurityEncodingValid r) :
    SecurityEncodingValid r' := by
  have eF := featureAt_of_agree h (by decide)
  have eS := agree_b64' h .SCR_EL3 (by decide)
  unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at hc ⊢
  simp only [Register.SCR_EL3, Regs.ref_BitVec_64, ← eS, ← eF] at hc ⊢
  exact hc

theorem nonSecure_of_agree {r r' : Regs} (h : Agree midLocs r r') (hc : NonSecureCycle r) :
    NonSecureCycle r' := by
  have eF := featureAt_of_agree h (by decide)
  have eS := agree_b64' h .SCR_EL3 (by decide)
  obtain ⟨a, b, c⟩ := hc
  refine ⟨(eF _).symm.trans a, ?_, ?_⟩
  · simpa only [haveEL, eF] using b
  · simpa only [Register.SCR_EL3, Regs.ref_BitVec_64, eS] using c

/-- The kernel-maintained configuration carries over agreement on `midLocs` and `EDSCR` (the MAIR
encodings come from the census side). -/
theorem kmc_of_agree {r r' : Regs} (h : Agree midLocs r r')
    (hE : r.bank_BitVec_32 ._EDSCR = r'.bank_BitVec_32 ._EDSCR) (hc : KernelMaintainedCfg r)
    (hmair : MairEncodingsWellFormed r') : KernelMaintainedCfg r' := by
  have h' : Agree (.bBitVec_32 ._EDSCR :: midLocs) r r' := by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · show Loc.copy (.bBitVec_32 ._EDSCR) r r' = r'
      simp only [Loc.copy]
      rw [hE]
      have e : RegMap.set r'.bank_BitVec_32 ._EDSCR (r'.bank_BitVec_32 ._EDSCR) =
          r'.bank_BitVec_32 := by
        funext k; by_cases hk : k = ._EDSCR <;> simp [RegMap.set, hk]
      rw [e]
    · exact h l hl
  have eF := featureAt_of_agree h (by decide)
  obtain ⟨atoms, ed, -, e0⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Ctx.holds_of_agree h' _ (fun a ha => ?_) atoms
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨_, rfl, by decide⟩
  · rcases ed with ed | ed
    · exact .inl ((Atom.holds_of_agree h' _ rfl (by decide)).symm.trans ed)
    · exact .inr ((Atom.holds_of_agree h' _ rfl (by decide)).symm.trans ed)
  · exact hmair
  · have e1 := agree_b64' h .SCR_EL3 (by decide)
    have e2 := agree_b64' h .HCR_EL2 (by decide)
    have e3 := agree_b64' h .TCR_EL1 (by decide)
    have e4 := agree_b64' h .TCR_EL2 (by decide)
    have e5 := agree_b32' h .SCR (by decide)
    have e6 := agree_features' h (by decide)
    unfold EL0E0pd1 at e0 ⊢
    rwa [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]

/-! ## The cycle -/

section Main
variable [hPmu : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [hUE : IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]

/-- `PMUEvent INST_RETIRED` then `userEnd` keep `EDSCR` (`pmu_edscr`; `userEnd`'s frame). -/
theorem retire_edscr {sR sP t : State} (hSR : StepReady sR) (hNS : NonSecureCycle sR.regs)
    (hel0 : sR.regs.PSTATE.EL = 0#2)
    (hP : (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sR = .ok () sP)
    (hU : userEnd sP = .ok () t) :
    t.regs.bank_BitVec_32 ._EDSCR = sR.regs.bank_BitVec_32 ._EDSCR := by
  obtain ⟨sP', hrunP, -, -, -, -, hregs⟩ :=
    hPmu.pmu_quiet sR hSR.off hSR.user PMU_EVENT_INST_RETIRED
  have e : sP' = sP := (EStateM.Result.ok.inj (hrunP.symm.trans hP)).2
  subst e
  have fSPE : Register.SPESampleInFlight.get sP'.regs = Register.SPESampleInFlight.get sR.regs := by
    have := congrArg Register.SPESampleInFlight.get hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fFeat : sP'.regs.FeatureImpl = sR.regs.FeatureImpl := by
    have := congrArg Regs.FeatureImpl hregs
    simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have fSCR : sP'.regs.bank_BitVec_64 .SCR_EL3 = sR.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrFun (congrArg Regs.bank_BitVec_64 hregs) .SCR_EL3
    simpa [Footprint.restore, CycleAmbient, Loc.copy, RegMap.set] using this
  have fMDSCR : sP'.regs.bank_BitVec_64 .MDSCR_EL1 = sR.regs.bank_BitVec_64 .MDSCR_EL1 := by
    have := congrFun (congrArg Regs.bank_BitVec_64 hregs) .MDSCR_EL1
    simpa [Footprint.restore, CycleAmbient, Loc.copy, RegMap.set] using this
  have fPS : sP'.regs.PSTATE = sR.regs.PSTATE := by
    have := congrArg Regs.PSTATE hregs; simpa [Footprint.restore, CycleAmbient, Loc.copy] using this
  have hel0P : sP'.regs.PSTATE.EL = 0#2 := by rw [fPS]; exact hel0
  have e1 : Register._EDSCR.get sP'.regs = Register._EDSCR.get sR.regs := hSE.pmu_edscr _ _ _ _ hP
  have a := hUE.userEnd_agree sP' t (by rw [fSPE]; exact hSR.off.speIdle)
    (fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) hU (.bBitVec_32 ._EDSCR) (by decide)
  · exact (agree_b32' a ._EDSCR (List.mem_singleton_self _)).symm.trans e1
  · unfold featureAt; rw [fFeat]; exact hNS.1
  · unfold haveEL featureAt; rw [fFeat]; exact hNS.2.1
  · show _get_SCR_EL3_Type_NS (sP'.regs.bank_BitVec_64 .SCR_EL3) = 1#1
    rw [fSCR]; exact hNS.2.2
  · unfold noAArch32Above featureAt; rw [fFeat]; exact hSR.user.noAArch32Above
  · unfold featureAt; rw [fFeat]; exact hSR.user.aa64el0
  · rw [hel0P]; exact fun h => absurd h (by decide)
  · show _get_MDSCR_EL1_Type_SS (sP'.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
    rw [fMDSCR]; exact hSR.off.mdscr.1

variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

/-- After the program: S3's `ExecW` at `sMid`, which carries to `t` on `midLocs` and `EDSCR`. -/
theorem mid_facts {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s)
    (hWR : WitnessedRetry inv s c acc) (hRS : S3RunScope real @LandScopeQ357S inv s) {t : State}
    (hrun : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (hout : CycleOutcome real inv s t) (hnoexc : ∀ cls, ¬ CycleExc real inv s t cls) :
    ∃ sX sMid : State, ExecW sX sMid ∧ Agree midLocs sMid.regs t.regs ∧
      t.regs.bank_BitVec_32 ._EDSCR = sMid.regs.bank_BitVec_32 ._EDSCR := by
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid _ _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    rcases hmid with h | ⟨h, hel⟩
    · obtain ⟨hW, sP, hP, hU⟩ := instrOk_phases H hcs hWR hRS hrun hreach hform h
      have hE := endAgree H hcs hWR hRS hrun hreach hform h
      obtain ⟨⟨hSR, hNS⟩, -⟩ := id hW
      refine ⟨sX, sMid, hW, agree_of_singletons fun l hl => hE l (midLocs_end l hl), ?_⟩
      exact retire_edscr hSR hNS hSR.user.el0 hP hU
    · obtain ⟨hW, -⟩ := instrTaken_phases H hcs hWR hRS hrun hreach hform h hel
      have hE := endAgree_taken H hcs hWR hRS hrun hreach hform h hel
      refine ⟨sX, sMid, hW, agree_of_singletons fun l hl =>
        hE l (fun x hx => midLocs_end l hl x (List.mem_append_right _ hx)), ?_⟩
      exact (agree_b32' (hE (.bBitVec_32 ._EDSCR) (by decide)) ._EDSCR
        (List.mem_singleton_self _)).symm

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

/-- **M1a (P5), generic in the model facts.** -/
theorem cycleKeeps_gen (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    CycleKeepsUser canon @LandScopeQ357S keepLocs := by
  intro real _ _ inv s c acc t w sF H hcs hWR hRS hfetch hav hK hcyc
  have hS0 : Agree keepLocs (seeReset s).regs t.regs :=
    cycle_agree keepLocs_reach keepLocs_end hS4 H hcs hWR hRS hfetch hav hcyc
  obtain ⟨hrun, hout, hnoexc, htEL0⟩ := hcyc
  obtain ⟨sX, sMid, hW, hM0, hED0⟩ := mid_facts H hcs hWR hRS hrun hout hnoexc
  have hS : Agree keepLocs (seeReset s).regs (seeReset t).regs :=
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

end Main

/-- **M1a (P5).** A user cycle (from the D306 SEE reset) whose fetched word's forms avoid
`keepLocs` keeps `CycleReadyKept` at the next SEE reset, with every model fact from the exports (no
open hypothesis). `fullInventory` is the card's canonical table (`s3Canon`). -/
theorem cycleKeepsUser :
    CycleKeepsUser IsaWitness.Release.Export.FormInventory.fullInventory @LandScopeQ357S keepLocs :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  cycleKeeps_gen IsaWitness.Export.S4.s4_fetchInstr

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
