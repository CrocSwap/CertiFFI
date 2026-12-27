/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferEndpointWitness

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

set_option maxRecDepth 20000 in
/-- Same synthetic Linux step as the run proof. Turning the model TLB on
preserves the user register view but invalidates the chain. -/
theorem endpointExample (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (tid : Nat) (path : List UInt8) (fp : State → List Buffer)
    (features : ArmFull.Feature → Bool) (runs : RealRun → Prop) :
    ∃ D : DeploymentConstraints (linuxOS vvar vdso fa),
      CardEntryS 0x80#64 0#64 0#64 stS ∧
      EnvChain (linuxOS vvar vdso fa) D tid (kW tid) stS (kW tid) stS ∧
      ChipConfAt stS ∧ HostCfg (seeReset stS) ∧ IsaWitness.Std.Cycle.Proof.CfgScope (seeReset stS) ∧
      ModelEmulatorOff (seeReset stS) ∧ IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset stS) ∧
      Register.__tlb_enabled.get stS.regs = false ∧
      ∃ bad : State, (userSide bad).regs = (userSide stS).regs ∧
        Register.__tlb_enabled.get bad.regs = true ∧
        ¬ EnvChain (linuxOS vvar vdso fa) D tid (kW tid) stS (kW tid) bad := by
  obtain ⟨D, prior, chain, -⟩ :=
    EntryTransfer.endpoint_input vvar vdso fa tid path fp features runs
  obtain ⟨chip, host, scope, emu, user, tlb⟩ := atPre prior chain
  let bad := { stS with regs := Register.__tlb_enabled.set true stS.regs }
  have onAt : Register.__tlb_enabled.get bad.regs = true := rfl
  refine ⟨D, prior, chain, chip, host, scope, emu, user, tlb, bad, rfl, onAt, fun h => ?_⟩
  have off := (atPre prior h).2.2.2.2.2
  rw [onAt] at off
  cases off

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformEndpoint
