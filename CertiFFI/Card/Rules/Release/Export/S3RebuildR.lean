/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildR
public import IsaWitness.Release.Export.S3RebuildRDefs
public import IsaWitness.Release.Interface.InstructionBytes
public import OSWitness.Deploy.Execution.Premises

public import CertiFFI.Card.Rules.Release.Export.S3Rebuild

/-!
# `Release.Export.S3RebuildR`: the S3 rebuild when the next word may not be resident (D2376)

`S3Rebuild.s3Rebuild` asks the next word's code bytes to be resident at `t` (`NextWordFacts.hcode`,
`CodeAtPC`). A user page can be migrated between two cycles, so a card whose invariant must survive
migration cannot supply that. This file rebuilds S3 at `t` without it:

* `fetch_alts_cases`: an EL0 fetch translation with no residual either succeeds with one
  alternative or faults with one `(k, lvl)` on every alternative (proved from `translate`; the only
  mixed case, an executable Device leaf, has the `instrDevice` residual);
* `NextWordFactsR`: `NextWordFacts` with `hcode` replaced by facts that hold at a non-resident
  `t`: the fetch residual is empty, a successful fetch walk reaches backed, non-MMIO bytes
  (conditional on the walk succeeding), and any word the fetch returns is the code word (values
  only, over the FETCH path);
* `s3RebuildR`: either the S3 `Start` at `t` (the fetch succeeds and reads the code word) or the
  faulting start `FaultStart` at `t` (every fetch alternative faults; S3's `.fault` arm).
-/

open IsaWitness.Release.Export.S3Rebuild (next_agree next_cfgCarry next_mem next_noIllegal next_noReset next_noStep)
open IsaWitness.Release.Export.S3RebuildCfg (rLocs rLocs_sub rebuildAvoid)
open IsaWitness.Release.Export.S3RebuildR (FaultStart NextWordFactsR fetch_alts_cases okResult_alts wordPrem_of_reads)
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Assumptions.L1CycleStartPremises357S (chip osMaintained runState word)
open IsaWitness.Release.Export.Assumptions (WordPremises357S)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section

open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.Memory.Translation.Scope357
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open IsaWitness.Release.Export.WordRunOfCode
open IsaWitness.Release.Instruction.Translation.Scope357
namespace CertiFFI.Card.Rules.Release.Export.S3RebuildR
open IsaWitness.Release.Export.CodeFetchView

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild

set_option autoImplicit false

/-- **S3RebuildR.** One user cycle from a `Start` at `s` gives, at `t`, either a `Start` whose fetch
reads the next code word or a `FaultStart` (every fetch alternative faults). The case split is
proved from the fetch translation (`fetch_alts_cases`); residency is not assumed. -/
theorem s3RebuildR {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    {b0 b1 b2 b3 : BitVec 8}
    (B : Start real inv s c acc w sF) (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) (hdb : DataMemoryBacked (seeReset t))
    (N : NextWordFactsR inv (seeReset t) b0 b1 b2 b3) :
    (∃ (c' : Cfg) (acc' : AccessDescriptor) (sF' : State),
      Start real inv t c' acc' (codeWord b0 b1 b2 b3) sF') ∨
    ∃ (c' : Cfg) (acc' : AccessDescriptor), FaultStart real inv t c' acc' := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S3Fetch.facts
  have hC := next_cfgCarry B hav hcyc
  have hM := next_mem B hav hcyc
  obtain ⟨hK, hP⟩ := next_kept B hav hcyc
  have hAg := next_agree B hav hcyc
  obtain ⟨c', acc', hacc, hIn, hoa, hres, hbk⟩ := N.hcfg
  have hacc' : accessOf acc' true = fetchAccess :=
    IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access hacc
  have hpa := IsaWitness.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset t) hoa
  have eF := featureAt_of_agree hAg (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  -- the fetch outcome at `t`, its reads, and (ok arm) the fetched word
  have arms : (FetchTranslationOutcome (seeReset t) (seeReset t).regs._PC c' acc' ∧
      (∀ alt ∈ (translate c' (memOf (seeReset t)) (accessOf acc' true)
        (seeReset t).regs._PC).alts, ∀ pa a g p, alt.outcome = .ok pa a g p →
          readWordLE (applyUpdate c'.ee (seeReset t).mem alt.update) pa =
            codeWord b0 b1 b2 b3) ∧
      fetchWord? (seeReset t) (seeReset t).regs._PC = some (codeWord b0 b1 b2 b3)) ∨
      (FetchTranslationOutcome (seeReset t) (seeReset t).regs._PC c' acc' ∧
      ∃ k lvl, ∀ alt ∈ (translate c' (memOf (seeReset t)) fetchAccess
        (seeReset t).regs._PC).alts, alt.outcome = .fault k lvl) := by
    rcases fetch_alts_cases c' (memOf (seeReset t)) _ hres with ⟨pa, up, hok⟩ | ⟨k, lvl, hall⟩
    · have mmio : ∀ i < 4, isMMIO (pa + i) = false := fun i hi => (hbk pa up hok i hi).1
      have backed : ∀ i < 4, ((applyUpdate c'.ee (seeReset t).mem up).get? (pa + i)).isSome :=
        fun i hi => (hbk pa up hok i hi).2
      have hfw0 := IsaWitness.ModelIface.Arch.S3Fetch.Facts.fetchWord_readWordLE
        (seeReset t) _ c' pa up hIn.cfg N.hal hok mmio backed
      have hword := N.hword _ hfw0
      obtain ⟨at', nG, gp, halts⟩ := okResult_alts hok
      refine Or.inl ⟨.mapped hIn hM ?_, ?_, hword ▸ hfw0⟩
      · intro alt hm
        rw [hacc', halts, List.mem_singleton] at hm
        subst hm
        exact ⟨pa, at', nG, gp, rfl, mmio, hpa pa up hok, backed⟩
      · intro alt hm pa' a g p ho
        rw [hacc', halts, List.mem_singleton] at hm
        subst hm
        simp only [Outcome.ok.injEq] at ho
        obtain ⟨rfl, -⟩ := ho
        exact hword
    · exact Or.inr ⟨.fault k lvl hIn hM (by rw [hacc']; exact hall), k, lvl, hall⟩
  have tr : FetchTranslationOutcome (seeReset t) (seeReset t).regs._PC c' acc' := by
    rcases arms with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have hrd : ∀ alt ∈ (translate c' (memOf (seeReset t)) (accessOf acc' true)
      (seeReset t).regs._PC).alts, ∀ pa a g p, alt.outcome = .ok pa a g p →
        readWordLE (applyUpdate c'.ee (seeReset t).mem alt.update) pa = codeWord b0 b1 b2 b3 := by
    rcases arms with ⟨-, h, -⟩ | ⟨-, k, lvl, hall⟩
    · exact h
    · intro alt hm pa a g p ho
      rw [hacc'] at hm
      rw [hall alt hm] at ho
      cases ho
  have hW : WordPremises357S IsaWitness.Release.Export.FormInventory.fullInventory inv (seeReset t) c'
      acc' :=
    wordPrem_of_reads hrd N.hcls N.hldxp N.himp N.hesb N.h357
      (fun h => B.H.ls64Out (by rw [eF]; exact h)) B.H.invCanon
  have start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory inv
      (seeReset t) c' acc' :=
    { chip := ⟨hK.ready.aa64el0, hK.ready.noAArch32Above, hK.ready.implementationParameters,
        hK.ready.securityEncoding, hK.ready.census, hC.intCfg, hC.nonSecure, hC.gcsEnRes0,
        hC.ls64Dep, hC.noMteStoreOnly, hC.mte4PAuth2, ⟨hC.esm, hC.pien⟩⟩
      osMaintained := ⟨hK.ready.cfg.software, hK.ready.cfg.debugOff, hK.ready.cfg.catchQuiet,
        hK.ready.cfg.cycleReady, hC.syncCfg, hM, hC.pmuUserOff, next_noStep B hav hcyc, hdb⟩
      word := hW
      runState := ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.seeClean, hK.ready.noTx, hacc, tr,
        by rw [hacc']; exact hres, next_noReset B hcyc, next_noIllegal B hav hcyc⟩ }
  have H' := OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have hword := word_of_startG start
  have hWR : WitnessedRetry inv (seeReset t) c' acc' := by
    intro alt halt pa a g p hok f0 f h0 hab
    rw [hrd alt halt pa a g p hok] at h0 hab
    exact N.hretry f0 f h0 hab
  have hRS :=
    IsaWitness.Release.Export.Memory.Translation.Scope357.runScope_of_word357S real inv _ H'.invCanon hword
  have hRT :=
    IsaWitness.Release.Instruction.Translation.Scope357.retryScope_of_word357S real inv _ H'.invCanon hword
  rcases arms with ⟨-, -, hfw⟩ | ⟨-, hfault⟩
  · have scope0 : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset t) :=
      ⟨hK.ready.el0, hK.ready.aarch64, next_noIllegal B hav hcyc, N.hal,
        hK.ready.cfg.debugOff.mdscr.1, ⟨acc', c', hacc, hIn⟩⟩
    obtain ⟨sF', hrun⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
      (seeReset t) scope0 _ hfw
    exact Or.inl ⟨c', acc', sF', H', hK.scope, hWR, hRS, hRT, hrun, hK, hP⟩
  · exact Or.inr ⟨c', acc', H', hK.scope, hWR, hRS, hRT, hfault, hK, hP⟩

end CertiFFI.Card.Rules.Release.Export.S3RebuildR
