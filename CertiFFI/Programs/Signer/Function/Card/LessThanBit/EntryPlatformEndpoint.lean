/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParamsConf
import CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync
import CertiFFI.Card.Bridge.ModelIface.Step.EntryRegime
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std.Leak.WalkRegime
set_option autoImplicit false

private theorem hostEq {s t : State} (eq : t.regs = s.regs) (host : HostCfg s)
    (rme : featureAt s.regs .FEAT_RME = false) : HostCfg t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have off : featureAt t.regs .FEAT_RME = false := by rw [eq]; exact rme
  refine ⟨?_, ?_, ?_⟩
  · rw [runVal_regime t off, eq, ← runVal_regime s rme]
    exact host.1
  · rw [eq]; exact host.2.1
  · rw [eq]; exact host.2.2

/-- B3 at the actual pre-action endpoint. Register equality suffices for the
model controls and feature values. The fetch descriptor and backing still
require independent evidence at b. This says nothing about PE placement. -/
theorem atPre {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {ka kb : O.K} {a b : State} {base pa pb : BitVec 64}
    (prior : CardEntryS base pa pb a) (chain : EnvChain O D tid ka a kb b) :
    ChipConfAt b ∧ HostCfg (seeReset b) ∧ IsaWitness.Std.Cycle.Proof.CfgScope (seeReset b) ∧
      ModelEmulatorOff (seeReset b) ∧ CycleKeepsUserOk.userP (seeReset b) ∧
      Register.__tlb_enabled.get b.regs = false := by
  have eq := envChain_regs chain
  have reset : (seeReset b).regs = (seeReset a).regs :=
    congrArg (Register.SEE.set (-1)) eq
  refine ⟨⟨?_, ?_, ?_⟩, hostEq reset prior.host prior.chip.intCfg.1.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · exact CertiFFI.Card.Execution.Cycle.Export.MemFetchAsync.chipPremises_of_regs_eq
      prior.chip reset
  · rw [eq]; exact prior.feat
  · rw [eq]; exact prior.featOff
  · unfold IsaWitness.Std.Cycle.Proof.CfgScope
    rw [reset]; exact prior.cfgScope
  · unfold ModelEmulatorOff
    rw [reset]; exact prior.emu
  · unfold CycleKeepsUserOk.userP
    rw [reset]; exact prior.user
  · rw [eq]; exact prior.tlb

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
