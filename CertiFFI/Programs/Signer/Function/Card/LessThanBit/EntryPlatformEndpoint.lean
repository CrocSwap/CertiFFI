/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.PendFacts
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParamsConf
import CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync
import CertiFFI.Card.Bridge.ModelIface.Step.EntryRegime
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

open IsaWitness.Release.Export.SvebEnvRebuild (kept_of_pend)
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std.Leak.WalkRegime
open IsaWitness.Release.Export.SvebEnvRebuild (kept_of_pend)
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
set_option autoImplicit false

private theorem hostEq {s t : State} (pend : SamePend s.regs t.regs) (host : HostCfg s)
    (rme : featureAt s.regs .FEAT_RME = false) : HostCfg t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨_, eq⟩ := pend
  have off : featureAt t.regs .FEAT_RME = false := by rw [eq]; exact rme
  have regime : regimeV t.regs = regimeV s.regs := by rw [eq]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [runVal_regime t off, regime, ← runVal_regime s rme]
    exact host.1
  · rw [eq]; exact host.2.1
  · rw [eq]; exact host.2.2

/-- The cycle readiness bundle from the entry record. -/
theorem kept_of_entry {s : State} {base pa pb : BitVec 64} (prior : CardEntryS base pa pb s) :
    CycleReadyKept (seeReset s) :=
  ⟨⟨prior.run.el0, prior.run.aarch64, prior.chip.aa64el0, prior.chip.noAArch32Above,
    prior.chip.implementationParameters, prior.chip.securityEncoding, prior.chip.census,
    prior.run.seeClean, prior.run.noTx,
    ⟨prior.os.software, prior.os.debugOff, prior.os.catchQuiet, prior.os.cycleReady⟩⟩,
    prior.cfgScope, prior.emu⟩

/-- B3 at the actual pre-action endpoint. Equality of the registers up to the pending interrupt
suffices for the
model controls and feature values. The fetch descriptor and backing still
require independent evidence at b. This says nothing about PE placement. -/
theorem atPre {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {ka kb : O.K} {a b : State} {base pa pb : BitVec 64}
    (prior : CardEntryS base pa pb a) (chain : EnvChain O D tid ka a kb b) :
    ChipConfAt b ∧ HostCfg (seeReset b) ∧ IsaWitness.Std.Cycle.Proof.CfgScope (seeReset b) ∧
      ModelEmulatorOff (seeReset b) ∧ IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset b) ∧
      Register.__tlb_enabled.get b.regs = false := by
  have pend := (envChain_regs chain).seeReset
  have kept := kept_of_pend pend prior.chip.nonSecure (kept_of_entry prior)
  have chip := PendFacts.chip_of_pend pend prior.chip
  have host := hostEq pend prior.host prior.chip.intCfg.1.2.2.2.2.1
  obtain ⟨_, eq⟩ := envChain_regs chain
  obtain ⟨_, reset⟩ := pend
  refine ⟨⟨?_, ?_, ?_⟩, host, kept.scope, kept.emuOff, ?_, ?_⟩
  · exact chip
  · rw [eq]; exact prior.feat
  · rw [eq]; exact prior.featOff
  · unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP
    rw [reset]; exact prior.user
  · rw [eq]; exact prior.tlb

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
