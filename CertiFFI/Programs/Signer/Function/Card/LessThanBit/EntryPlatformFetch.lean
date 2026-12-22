/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
import CertiFFI.Card.Bridge.ModelIface.Arch.EntryFetch
import CertiFFI.Card.Bridge.ModelIface.Core.Export.ModelFacts
import CertiFFI.Card.Bridge.ModelIface.Core.Export.ModelFactsAdd
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.ArchFacts
import CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync
set_option autoImplicit false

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
  have reset : (seeReset b).regs = (seeReset a).regs :=
    congrArg (Register.SEE.set (-1)) (envChain_regs chain)
  obtain ⟨c, acc, fetch, scope, width⟩ := prior.cfg0
  have access : Translate.accessOf acc true = fetchAccess := by
    have h := (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs.ifetch_access_of_regs (t := seeReset a) scope rfl).2
    rw [fetch, Option.map_some] at h
    exact Option.some.inj h
  have bytes : WalkBytesKept (seeReset a) (seeReset b) (seeReset a).regs._PC acc c := by
    unfold CertiFFI.Card.Execution.Proof.Translation.WalkBytesKept
    rw [access]
    exact kept c scope.cfg
  have hscope := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope.scope_of_walk scope reset (CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync.walk bytes) bytes
  obtain ⟨actual, ha, _, hs⟩ := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs.fetchAcc_of_scope fetch hscope
  refine ⟨c, actual, ha, ?_, width⟩
  rw [reset]
  exact hs

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
