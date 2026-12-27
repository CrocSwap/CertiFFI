/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferWalk
import CertiFFI.Card.Rules.Release.Export.EntryFetchCfg
import CertiFFI.Card.Rules.Release.Export.SveV1Closed
import CertiFFI.Card.Bridge.ModelIface.Arch.EntryFetch
import CertiFFI.Card.Bridge.ModelIface.Core.Export.ModelFacts
import CertiFFI.Card.Bridge.ModelIface.Core.Export.ModelFactsAdd
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.ArchFacts
import CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync

open IsaWitness.Release.Export.Proof.Translation (WalkBytesKept)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Translate modelFacts_ForArch step_S3ExecChain step_S3MemHelpers)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
set_option autoImplicit false
attribute [local instance] modelFacts_ForArch arch_ArchFacts_Translate step_S3ExecChain step_S3MemHelpers

/-- B39 on a path that preserves the current instruction's walk bytes.
Other memory may change. Recover the actual descriptor at the endpoint,
without assuming equality of oracle draws or full access descriptors. -/
theorem fetchAtPre {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {ka kb : O.K} {a b : State} {base pa pb : BitVec 64}
    (prior : CardEntryS base pa pb a) (chain : EnvChain O D tid ka a kb b)
    (kept : ∀ c, Translate.cfgAt (seeReset a) (seeReset a).regs._PC = some c →
      ∀ d ∈ (Translate.translate c (Translate.memOf (seeReset a)) fetchAccess
        (seeReset a).regs._PC).reads, ∀ i < 8, b.mem.get? (d + i) = a.mem.get? (d + i)) :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset b) = some acc ∧
      Translate.InScope (seeReset b) (seeReset b).regs._PC acc c ∧ c.oaBits < 56 := by
  have pend := (envChain_regs chain).seeReset
  have ready := CertiFFI.Card.Rules.Release.Export.SvebEnvRebuild.kept_of_pend pend
    prior.chip.nonSecure (kept_of_entry prior)
  have chip := PendFacts.chip_of_pend pend prior.chip
  obtain ⟨c, acc, fetch, scope, width⟩ := prior.cfg0
  have access : Translate.accessOf acc true = fetchAccess := by
    have h := (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs.ifetch_access_of_regs (t := seeReset a) scope rfl).2
    rw [fetch, Option.map_some] at h
    exact Option.some.inj h
  have bytes : WalkBytesKept (seeReset a) (seeReset b) (seeReset a).regs._PC acc c := by
    unfold IsaWitness.Release.Export.Proof.Translation.WalkBytesKept
    rw [access]
    exact kept c scope.cfg
  have walk := CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync.walk bytes
  rw [access] at walk
  have pc : (seeReset b).regs._PC = (seeReset a).regs._PC := by
    obtain ⟨_, reset⟩ := pend
    rw [reset]; rfl
  have noReset : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset a) := prior.run
  have exec : CycleExecReady (seeReset b) :=
    ⟨⟨ready.ready.cfg.debugOff, ⟨ready.ready.el0, ready.ready.aarch64, ready.ready.noAArch32Above,
      ready.ready.securityEncoding, ready.ready.aa64el0, ready.ready.census.pmuCounters⟩,
      ready.ready.cfg.cycleReady, by
        obtain ⟨_, reset⟩ := pend
        rw [reset]; exact noReset.hnoReset⟩, chip.nonSecure⟩
  have cfg : Translate.cfgAt (seeReset b) (seeReset b).regs._PC = some c := by
    rw [pc, PendFacts.cfgAt_of_pend pend]; exact scope.cfg
  obtain ⟨actual, ha, hs⟩ := CertiFFI.Card.Rules.Release.Export.SvebM1b.fetchScopeAt exec cfg (by
    intro d hd i hi
    rw [pc, walk] at hd
    have old := EntryTransfer.fetch_backed prior.os.dataBacked (fun _ => True) _ trivial c
      scope.cfg d hd i hi
    have same := kept c scope.cfg d hd i hi
    exact ⟨by rw [show (seeReset b).mem.get? (d + i) = (seeReset a).mem.get? (d + i) from same]; exact old.1,
      old.2⟩)
  exact ⟨c, actual, ha, hs, width⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
