/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebEnvRebuildFacts
public import IsaWitness.Release.Export.SvebEnvRebuild
public import IsaWitness.Release.Interface.InstructionBytes
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
/-!
# SvebEnvRebuild: the cycle-start bundle across a register-preserving state change (B2 hEnv)

An environment step of the thread (OSWitness `EnvChain`) keeps the thread's registers and may
change memory. `env_start`: from a rebuild `Start` at `s`, a state `p` with `p.regs = s.regs`, the
data-memory backing at `seeReset p` and the next word's facts at `seeReset p` (both about `p`'s
memory, supplied by the caller), there is a `Start` at `p` fetching that word. Every register fact
is carried by the register equality; every memory-dependent fact (the fetch, its walk and
translation outcome, `noResidual`, the data-memory backing) comes from the hypotheses at `p`.
-/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (cfgCarry_of_agree cfgCarry_of_hyp noAlignCheck_of_agree rLocs rLocs_sub rebuildLocs)
open IsaWitness.Release.Export.SvebEnvRebuild (kept_of_pend)
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Assumptions.L1CycleStartPremises357S (chip osMaintained runState word)
open IsaWitness.Release.Export.CycleKeepsUser (answers_unique census_of_agree keepLocs kmc_of_agree midLocs)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.Memory.Translation.Scope357
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.NextWordFacts
open IsaWitness.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open IsaWitness.Release.Export.WordRunOfCode
open IsaWitness.Release.Instruction.Translation.Scope357
namespace CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild
open IsaWitness.Release.Export.CodeFetchView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Std.Release IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false

/-- **B2 kit half.** A rebuild `Start` at `s`, a state `p` with the same registers (the pending
interrupt may differ), and `p`'s own
memory facts (data-memory backing, the next word's facts at `seeReset p`) give a `Start` at `p`
fetching the word. As `S3Rebuild.s3Rebuild`, with the register transports by equality. -/
theorem env_start {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s p : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    {b0 b1 b2 b3 : BitVec 8}
    (B : Start real inv s c acc w sF) (h : SamePend s.regs p.regs)
    (hdb : DataMemoryBacked (seeReset p)) (N : NextWordFacts inv (seeReset p) b0 b1 b2 b3) :
    ∃ (c' : Translate.Cfg) (acc' : AccessDescriptor) (sF' : State),
      Start real inv p c' acc' (codeWord b0 b1 b2 b3) sF' := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S3Fetch.facts
  have hs := h.seeReset
  have hAg : Agree rebuildLocs (seeReset s).regs (seeReset p).regs := hs.agree (by decide +kernel)
  have hC := cfgCarry_of_agree hAg (cfgCarry_of_hyp B.H)
  have hM : Mem.Store.MemPremises (seeReset p) :=
    ⟨hC.lse2, hC.noMTE2, noAlignCheck_of_agree hAg B.H.ready.el0
      B.H.ready.noAArch32Above ⟨0, B.H.hdataBacked.cfg 0⟩ B.H.memCfg.noAlignCheck⟩
  have hK : CycleReadyKept (seeReset p) := kept_of_pend hs B.H.nonSecure B.hK
  obtain ⟨x, hr⟩ := hs
  have hP : userP (seeReset p) := by unfold userP; rw [hr]; exact B.hP
  have nStep : (seeReset p).regs.PSTATE.SS = 0#1 := by rw [hr]; exact B.H.noStep
  have nIll : (seeReset p).regs.PSTATE.IL = 0#1 := by rw [hr]; exact B.H.hnoIllegal
  have nRes : BttNotReset (seeReset p).regs := by rw [hr]; exact B.H.hnoReset
  obtain ⟨c', acc', hacc, hIn, hoa⟩ := N.hcfg
  have hpa := IsaWitness.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset p) hoa
  have eF := featureAt_of_agree hAg (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  obtain ⟨hW, -, tr, res⟩ := IsaWitness.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := IsaWitness.Release.Export.FormInventory.fullInventory) hacc hIn hM N.hal hpa N.hcode
    N.hcls N.hldxp N.himp N.hesb N.h357
    (fun h => B.H.ls64Out (by rw [eF]; exact h)) B.H.invCanon
  obtain ⟨-, -, hrd⟩ := IsaWitness.Release.Export.WordRunOfCode.fetchRun_of_code hacc hIn hM
    N.hal hpa N.hcode
  have start : L1CycleStartPremises357S IsaWitness.Release.Export.FormInventory.fullInventory inv
      (seeReset p) c' acc' :=
    { chip := ⟨hK.ready.aa64el0, hK.ready.noAArch32Above, hK.ready.implementationParameters,
        hK.ready.securityEncoding, hK.ready.census, hC.intCfg, hC.nonSecure, hC.gcsEnRes0,
        hC.ls64Dep, hC.noMteStoreOnly, hC.mte4PAuth2, ⟨hC.esm, hC.pien⟩⟩
      osMaintained := ⟨hK.ready.cfg.software, hK.ready.cfg.debugOff, hK.ready.cfg.catchQuiet,
        hK.ready.cfg.cycleReady, hC.syncCfg, hM, hC.pmuUserOff, nStep, hdb⟩
      word := hW
      runState := ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.seeClean, hK.ready.noTx, hacc, tr,
        res, nRes, nIll⟩ }
  have H' := OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  have hword := word_of_startG start
  have hWR : WitnessedRetry inv (seeReset p) c' acc' := by
    intro alt halt pa a g q hok f0 f h0 hab
    rw [hrd alt halt pa a g q hok] at h0 hab
    exact N.hretry f0 f h0 hab
  have scope0 : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset p) :=
    ⟨hK.ready.el0, hK.ready.aarch64, nIll, N.hal,
      hK.ready.cfg.debugOff.mdscr.1, ⟨acc', c', hacc, hIn⟩⟩
  obtain ⟨sF', hrun⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (seeReset p) scope0 _ (IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code N.hcode)
  refine ⟨c', acc', sF', ?_⟩
  exact ⟨H', hK.scope, hWR,
    IsaWitness.Release.Export.Memory.Translation.Scope357.runScope_of_word357S real inv _ H'.invCanon
      hword,
    IsaWitness.Release.Instruction.Translation.Scope357.retryScope_of_word357S real inv _ H'.invCanon
      hword, hrun, hK, hP⟩

end CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild
