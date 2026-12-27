/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.S3RebuildDefs
public import IsaWitness.Release.Export.FormInventory
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.UserSveMatched
public import CertiFFI.Card.Rules.Release.Export.WordRunOfCode
public import CertiFFI.Card.Rules.Release.Export.RetryScope357
public import CertiFFI.Card.Execution.Release.Export.WordScope357
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
/-!
# S3Rebuild R5: the cycle-start bundle at the next cycle (Doug D1746)

At the card's `fullInventory`, from this cycle's bundle at `seeReset s` and one `UserCycle s t`:
- `next_agree`: `Agree rebuildLocs` from `seeReset s` to `seeReset t` (R1 `rebuild_agree`, then the
  SEE reset, which `rebuildLocs` does not contain);
- `next_cfgCarry`, `next_mem`, `next_noStep`, `next_noIllegal`: R1's transports;
- `next_noReset`: R2 `instrCycle_bttKeep` (the SEE reset keeps `Branchtypetaken`);
- `next_kept`: M1a `cycleKeepsUserSplitPT` (`CycleReadyKept` and `userP`), with the M1a
  obligation from the rebuild one (`formAvoidsOkPL_locs_anti`).
The word side is surge's R4 (`wordRun_of_code`, `fetchRun_of_code`) at the next PC's code bytes
(`NextWordFacts`). `s3Rebuild` assembles `L1CycleStartPremises357S` at `seeReset t` and returns
`Start` there, with the next fetch at the code word.

OPEN (named hypotheses of `s3Rebuild`, none a model or chip premise):
- R3: `DataMemoryBacked (seeReset t)` (walk/page/tables; store-free cycles next, the general
  store case later);
- R3 `okLeaf_pa_lt_oa`: taken here as `c.oaBits < 56` in `NextWordFacts.hcfg` (`hpa_of_oa`);
- M1a OPEN (e): the first cycle's `Start` is the card's.
`NextWordFacts.hcode` at `seeReset t` comes from the card's `CodeAt (abiView _)`, so the card shows
the cycle kept its code bytes (the A-F7 footprint and code outside the store footprint; for
store-free cycles this is immediate).
-/
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Assumptions.L1CycleStartPremises357S (chip osMaintained runState word)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (retryScopePT runScopePT scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.S3RebuildCfg (CfgCarry)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Rules.Release.Export.BttKeep
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Cycle.InstrFrame
set_option autoImplicit false

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}

/-- **An `.instr` user cycle keeps `BttNotReset`** (the S3 bundle at `s` includes
`BttNotReset s.regs`). -/
theorem instrCycle_bttKeep {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc)
    (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) (hcyc : InstrCycle real inv s t) :
    BttNotReset t.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    IsaWitness.Release.s3V2Facts_of_remaining fullInstance rfl
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid _ _ =>
    obtain ⟨_, _, hreach⟩ := hexec
    rcases hmid with h | ⟨h, hel⟩
    · obtain ⟨hW, sP, hP, hU⟩ := instrOk_phases H hcs hWR hRS hrun hreach hform h
      obtain ⟨⟨hSR, hNS⟩, -⟩ := hW
      obtain ⟨u, t', ev, done, kept, -⟩ := IsaWitness.Std.SveV1.finishRetired ⟨hSR, hNS⟩
      have e1 : EStateM.Result.ok () u = .ok () sP := ev.symm.trans hP
      cases e1
      have e2 : EStateM.Result.ok () t' = .ok () t := done.symm.trans hU
      cases e2
      exact kept
    · obtain ⟨hW, hU⟩ := instrTaken_phases H hcs hWR hRS hrun hreach hform h hel
      obtain ⟨⟨hSR, hNS⟩, -⟩ := hW
      have ep : StepInt.CycleEpilogueReady sMid := by
        refine (cycleEpilogueReady_iff sMid).2 ⟨hSR.off.speIdle, fun _ =>
          (cycleEndRouting_iff sMid).2 ?_⟩
        refine ⟨hNS.1, hNS.2.1, hNS.2.2, hSR.user.noAArch32Above, hSR.user.aa64el0,
          ?_, hSR.off.mdscr.1⟩
        rw [hSR.user.el0]
        exact fun disabled => False.elim ((by decide : _ ≠ _) disabled)
      obtain ⟨t', done, kept, -⟩ :=
        IsaWitness.Std.SveV1.finishTaken ep hSR.btt
      have e2 : EStateM.Result.ok () t' = .ok () t := done.symm.trans hU
      cases e2
      exact kept

end CertiFFI.Card.Rules.Release.Export.BttKeep

open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.WordPremises357S
open CertiFFI.Card.Execution.Memory.Translation.Scope357
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open CertiFFI.Card.Rules.Release.Export.WordRunOfCode
open CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357
namespace CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CodeFetchView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.CodeFetchView
set_option autoImplicit false

/-- `SEE` is not in the rebuild list. -/
theorem see_rebuildLocs : ∀ l ∈ rebuildLocs, (Loc.bInt .SEE).overlaps l = false := by
  intro l hl
  have h : (rebuildLocs.all fun l => !(Loc.bInt .SEE).overlaps l) = true := by decide +kernel
  simpa using List.all_eq_true.1 h l hl

section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}

/-- The rebuild frame from `seeReset s` to `seeReset t`. -/
theorem next_agree (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    Agree rebuildLocs (seeReset s).regs (seeReset t).regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    s3V2Facts_of_remaining fullInstance rfl
  exact agree_comp (rebuild_agree IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS
    (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT) B.hfetch hav B.hK B.hP hcyc)
    (agree_seeReset see_rebuildLocs t)

theorem next_cfgCarry (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    CfgCarry (seeReset t) :=
  cfgCarry_of_agree (next_agree B hav hcyc) (cfgCarry_of_hyp B.H)

theorem next_kept (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    CycleReadyKept (seeReset t) ∧ userP (seeReset t) :=
  cycleKeepsUserSplitPT real inv s c acc t w sF B.H B.hcs B.hWR B.hRS B.hRT B.hfetch
    (formAvoidsOkPL_locs_anti avoidLocs_sub hav) B.hK B.hP hcyc

theorem next_noStep (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    (seeReset t).regs.PSTATE.SS = 0#1 :=
  (pstate_SS_of_agree (next_agree B hav hcyc)).symm.trans B.H.noStep

theorem next_noIllegal (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    (seeReset t).regs.PSTATE.IL = 0#1 :=
  (pstate_IL_of_agree (next_agree B hav hcyc)).symm.trans B.H.hnoIllegal

theorem next_mem (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t) :
    Mem.Store.MemPremises (seeReset t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hC := next_cfgCarry B hav hcyc
  exact ⟨hC.lse2, hC.noMTE2, noAlignCheck_of_agree (next_agree B hav hcyc) B.H.ready.el0
    B.H.ready.noAArch32Above ⟨0, B.H.hdataBacked.cfg 0⟩ B.H.memCfg.noAlignCheck⟩

theorem next_noReset (B : Start real inv s c acc w sF)
    (hcyc : UserCycle real inv s t) :
    BttNotReset (seeReset t).regs := by
  have h := CertiFFI.Card.Rules.Release.Export.BttKeep.instrCycle_bttKeep (t := t)
    B.H B.hcs B.hWR B.hRS hcyc
  exact h

end

/-! ### The next word (surge R4 inputs) and the assembly -/

/-- Every word an S3 run from a structural start reaches meets the word exclusions (generic
`inv`; as `UserClassCycle.scope357`). -/
theorem word_of_startG {inv : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S fullInventory inv u c acc) :
    ∀ sF sX drawn w, ReachExec u sF sX drawn w → WordOK357S w := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    s3V2Facts_of_remaining fullInstance rfl
  have H := OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  rintro f x dr w ⟨b, reach, fetch, -⟩
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts
      fullInventory := inferInstance
  obtain ⟨alts, _⟩ := facts.s3_partFetch inv u c acc H b dr reach
  rcases alts with ⟨alt, mem, pa, a, g, p, f', _, ok, eq, _⟩ | ⟨_, _, _, eq, _⟩
  · rw [eq] at fetch
    cases fetch
    exact start.word.word357 alt mem pa a g p ok
  · rw [eq] at fetch
    contradiction

/-- **S3Rebuild R5.** One user cycle from a `Start` at `s` (plus the per-word obligation `hav`)
gives a `Start` at `t` whose fetch reads the next code word. OPEN hypotheses: `hdb` (R3) and the
`c.oaBits < 56` of `N.hcfg` (R3 `okLeaf_pa_lt_oa`). -/
theorem s3Rebuild {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    {b0 b1 b2 b3 : BitVec 8}
    (B : Start real inv s c acc w sF) (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) (hdb : DataMemoryBacked (seeReset t))
    (N : NextWordFacts inv (seeReset t) b0 b1 b2 b3) :
    ∃ (c' : Translate.Cfg) (acc' : AccessDescriptor) (sF' : State),
      Start real inv t c' acc' (codeWord b0 b1 b2 b3) sF' := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S3Fetch.facts
  have hC := next_cfgCarry B hav hcyc
  have hM := next_mem B hav hcyc
  obtain ⟨hK, hP⟩ := next_kept B hav hcyc
  have hAg := next_agree B hav hcyc
  obtain ⟨c', acc', hacc, hIn, hoa⟩ := N.hcfg
  have hpa := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset t) hoa
  have eF := featureAt_of_agree hAg (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  obtain ⟨hW, -, tr, res⟩ := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := fullInventory) hacc hIn hM N.hal hpa N.hcode
    N.hcls N.hldxp N.himp N.hesb N.h357
    (fun h => B.H.ls64Out (by rw [eF]; exact h)) B.H.invCanon
  obtain ⟨-, -, hrd⟩ := CertiFFI.Card.Rules.Release.Export.WordRunOfCode.fetchRun_of_code hacc hIn hM
    N.hal hpa N.hcode
  have start : L1CycleStartPremises357S fullInventory inv
      (seeReset t) c' acc' :=
    { chip := ⟨hK.ready.aa64el0, hK.ready.noAArch32Above, hK.ready.implementationParameters,
        hK.ready.securityEncoding, hK.ready.census, hC.intCfg, hC.nonSecure, hC.gcsEnRes0,
        hC.ls64Dep, hC.noMteStoreOnly, hC.mte4PAuth2, ⟨hC.esm, hC.pien⟩⟩
      osMaintained := ⟨hK.ready.cfg.software, hK.ready.cfg.debugOff, hK.ready.cfg.catchQuiet,
        hK.ready.cfg.cycleReady, hC.syncCfg, hM, hC.pmuUserOff, next_noStep B hav hcyc, hdb⟩
      word := hW
      runState := ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.seeClean, hK.ready.noTx, hacc, tr,
        res, next_noReset B hcyc, next_noIllegal B hav hcyc⟩ }
  have H' := OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have hword := word_of_startG start
  have hWR : WitnessedRetry inv (seeReset t) c' acc' := by
    intro alt halt pa a g p hok f0 f h0 hab
    rw [hrd alt halt pa a g p hok] at h0 hab
    exact N.hretry f0 f h0 hab
  have scope0 : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset t) :=
    ⟨hK.ready.el0, hK.ready.aarch64, next_noIllegal B hav hcyc, N.hal,
      hK.ready.cfg.debugOff.mdscr.1, ⟨acc', c', hacc, hIn⟩⟩
  obtain ⟨sF', hrun⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (seeReset t) scope0 _ (CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code N.hcode)
  refine ⟨c', acc', sF', ?_⟩
  exact ⟨H', hK.scope, hWR,
    CertiFFI.Card.Execution.Memory.Translation.Scope357.runScope_of_word357S real inv _ H'.invCanon
      hword,
    CertiFFI.Card.Rules.Release.Instruction.Translation.Scope357.retryScope_of_word357S real inv _ H'.invCanon
      hword, hrun, hK, hP⟩

/-- **Iteration (reviewer-2 Note-3).** `s3Rebuild`'s output feeds the next M1a step directly: two
user cycles from one `Start` keep `CycleReadyKept` and `userP`. -/
theorem s3Rebuild_chain {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t t' : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} {b0 b1 b2 b3 : BitVec 8}
    (B : Start real inv s c acc w sF) (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) (hdb : DataMemoryBacked (seeReset t))
    (N : NextWordFacts inv (seeReset t) b0 b1 b2 b3)
    (hav' : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (codeWord b0 b1 b2 b3))
    (hcyc' : UserCycle real inv t t') :
    CycleReadyKept (seeReset t') ∧ userP (seeReset t') := by
  obtain ⟨c', acc', sF', B'⟩ := s3Rebuild B hav hcyc hdb N
  exact next_kept B' hav' hcyc'

/-- **Iteration, applied twice (boss 08:07Z).** `s3Rebuild`'s output is its own input. -/
theorem s3Rebuild_twice {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t t' : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} {b0 b1 b2 b3 e0 e1 e2 e3 : BitVec 8}
    (B : Start real inv s c acc w sF) (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) (hdb : DataMemoryBacked (seeReset t))
    (N : NextWordFacts inv (seeReset t) b0 b1 b2 b3)
    (hav' : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (codeWord b0 b1 b2 b3))
    (hcyc' : UserCycle real inv t t') (hdb' : DataMemoryBacked (seeReset t'))
    (N' : NextWordFacts inv (seeReset t') e0 e1 e2 e3) :
    ∃ (c'' : Translate.Cfg) (acc'' : AccessDescriptor) (sF'' : State),
      Start real inv t' c'' acc'' (codeWord e0 e1 e2 e3) sF'' := by
  obtain ⟨c', acc', sF', B'⟩ := s3Rebuild B hav hcyc hdb N
  exact s3Rebuild B' hav' hcyc' hdb' N'

end CertiFFI.Card.Rules.Release.Export.S3Rebuild
