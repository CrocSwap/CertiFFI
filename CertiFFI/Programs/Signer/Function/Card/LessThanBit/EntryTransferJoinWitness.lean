/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferJoin
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferEndpointWitness
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine OSWitness.Contract
open OSWitness.Linux OSWitness.Deploy OSWitness.Standard
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false

/-- Joint model check of the B3 system assembly and deployment projection.
The single environment effect returns to the same state with aliased operands.
Even full user-view equality would admit an invalid system endpoint. -/
theorem segment_input (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (tid : Nat) (path : List UInt8) (fp : State → List Buffer)
    (features : ArmFull.Feature → Bool) (runs : RealRun → Prop) :
    ∃ D : DeploymentConstraints (linuxOS vvar vdso fa),
      CardEntryS 0x80#64 0#64 0#64 stS ∧
      EnvChain (linuxOS vvar vdso fa) D tid (kW tid) stS (kW tid) stS ∧
      SysCfgR stS ∧ SysCfgM stS ∧ ResidentX 0x80#64 0#64 0#64 stS ∧
      ∃ bad, linuxResumeInv bad (kW tid) tid ∧ userSide bad = userSide stS ∧
        ¬ SysCfgR bad ∧ ¬ EnvChain (linuxOS vvar vdso fa) D tid (kW tid) stS (kW tid) bad := by
  obtain ⟨D, prior, chain, -⟩ := endpoint_input vvar vdso fa tid path fp features runs
  have entry := at_segment prior chain prior.os.dataBacked prior.rdd prior.leafA prior.leafB
    prior.walks prior.cfg0
  obtain ⟨sys, mem⟩ := ContractRepack.sysCfg_of_cardEntryS _ _ _ _ entry
  obtain ⟨bad, inv, same, pending, -⟩ := pending_resume tid
  have reject : ¬ SysCfgR bad := by
    intro cfg
    have eq := cfg.btypeNext
    rw [pending] at eq
    cases eq
  refine ⟨D, prior, chain, sys, mem, residentX_stS, bad, inv, same, reject, fun h => ?_⟩
  have eq := (at_pre prior h).2.1
  rw [pending] at eq
  cases eq

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
