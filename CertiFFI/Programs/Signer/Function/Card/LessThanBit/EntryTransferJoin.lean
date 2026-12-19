/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferWalk
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferEndpoint
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
public import CertiFFI.Card.Execution.Memory.Translation.AsyncMaintained
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.DebugOffRegs
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
set_option autoImplicit false
attribute [local instance] step_StepFacts step_S3ExecSet modelFacts_ForArch modelFacts_Add_PairReads

/-- B3 system entry at the pre-action state b of the same segment as a.
All memory-sensitive facts are demanded at b, including fetch scope after
a possible change of mappings. Residency and ViewKept remain separate. -/
theorem at_segment {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {ka kb : O.K} {a b : State} {base pa pb : BitVec 64}
    (prior : CardEntryS base pa pb a) (chain : EnvChain O D tid ka a kb b)
    (ram : DataMemoryBacked (seeReset b))
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset b))
    (leafA : ∀ i < 32, (Translate.el0ReadByte? (seeReset b) (pa + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset b) (pa + 8 + BitVec.ofNat 64 i))
    (leafB : ∀ i < 32, (Translate.el0ReadByte? (seeReset b) (pb + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset b) (pb + 8 + BitVec.ofNat 64 i))
    (cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset b) = some acc ∧
      Translate.InScope (seeReset b) (seeReset b).regs._PC acc c ∧ c.oaBits < 56) :
    CardEntryS base pa pb b := by
  obtain ⟨chip, host, scope, emu, user, tlb⟩ := EntryPlatformEndpoint.atPre prior chain
  obtain ⟨run, next, enc⟩ := at_pre prior chain
  have regs : (seeReset b).regs = (seeReset a).regs :=
    congrArg (Register.SEE.set (-1)) (envChain_regs chain)
  have dbg := CertiFFI.Card.Bridge.ModelIface.Step.Export.DebugOffRegs.debugOff_of_regs
    regs prior.os.debugOff
  have os := CertiFFI.Card.Execution.Std.Release.OsMaintainedPremises.of_regs_eq
    prior.os regs prior.run.el0 dbg ram
  exact ⟨rdd, leafA, leafB, walks_of_ram ram base, host, chip.chip, os, run, scope, emu, user, cfg0,
    next, chip.feat, chip.featOff, tlb, enc⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
