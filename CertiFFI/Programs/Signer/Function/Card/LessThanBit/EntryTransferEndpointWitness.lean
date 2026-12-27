/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferEndpoint
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResume
public import OSWitness.Standard.V1Cfg
public import OSWitness.Deploy.V1

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- Exercise the transfer on one Linux environment step. Changing only the
register equality to user-view equality would admit a pending resume.
No hypothesis about deployment execution is used. -/
theorem endpoint_input (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (tid : Nat) (path : List UInt8) (fp : State → List Buffer)
    (features : ArmFull.Feature → Bool) (runs : RealRun → Prop) :
    ∃ D : DeploymentConstraints (linuxOS vvar vdso fa),
      CardEntryS 0x80#64 0#64 0#64 stS ∧
      EnvChain (linuxOS vvar vdso fa) D tid (kW tid) stS (kW tid) stS ∧
      IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset stS) ∧
      Register.BTypeNext.get (seeReset stS).regs = 0#2 ∧ stS.regs.«__ThisInstrEnc» ≠ .__T16 ∧
      ∃ bad, linuxResumeInv bad (kW tid) tid ∧ userSide bad = userSide stS ∧
        ¬ EnvChain (linuxOS vvar vdso fa) D tid (kW tid) stS (kW tid) bad := by
  let D := V1.v1Deploy (linuxOS vvar vdso fa) path fp (V1Cfg.gb10Chip features)
    (V1Cfg.gb10Chip_agree features _)
    (fun _ _ _ hR hQ hC hE => V1Cfg.v1Maintains hR hQ hC hE) runs
  have chain := (ownStepW_stS vvar vdso fa D tid (fun _ _ _ _ _ h => h)).1
  obtain ⟨run, next, enc⟩ := at_pre cardEntryS_stS chain
  obtain ⟨bad, inv, view, pending, -⟩ := pending_resume tid
  refine ⟨D, cardEntryS_stS, chain, run, next, enc, bad, inv, view, fun h => ?_⟩
  have eq := (at_pre cardEntryS_stS h).2.1
  rw [pending] at eq
  cases eq

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
