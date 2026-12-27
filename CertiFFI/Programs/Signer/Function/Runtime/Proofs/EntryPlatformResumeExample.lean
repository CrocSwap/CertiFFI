/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.EntryPlatformResume
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformHost
public import CertiFFI.Card.OS.Standard.V1Witness
public import CertiFFI.Card.OS.Standard.V1W11M.Profile
public import OSWitness.Deploy.V1

open OSWitness.Standard.V1W11M (stM)
public section
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.OS.Standard.V1Witness CertiFFI.Card.OS.Standard.V1W11M
open OSWitness.Machine OSWitness.Deploy OSWitness.Contract OSWitness.Standard OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Release IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

/-- Joint synthetic inputs for the default deployment construction. Its
onCore test includes an existential match, independent of the CPU number. -/
theorem resumeExample (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (path : List UInt8) (fp : State → List Buffer) (runs : RealRun → Prop) :
    let features := featureAt stM.regs
    let d := V1.v1Deploy (linuxOS vvar vdso fa) path fp (V1Cfg.gb10Chip features)
      (V1Cfg.gb10Chip_agree features _)
      (fun _ _ _ hR hQ hC hE => V1Cfg.v1Maintains hR hQ hC hE) runs
    ∃ k : LinuxK,
      linuxResumeInv stM k 0 ∧ ChipConfAt stM ∧ HostCfg (seeReset stM) ∧
      d.observers.Quiet stM ∧ 0 ∈ d.placement.cpus ∧ d.chip.onCore 0 stM ∧
      ModelEmulatorOff stM ∧ OsMaintainedPremises (seeReset stM) ∧
      _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get stM.regs) ≠ 1#1 := by
  intro features d
  obtain ⟨_, _, k₀, _⟩ := v1_resume_nonvacuous
  let k := { k₀ with regions := fun _ => some fullRegion, pacKeys := fun _ => pacKeysOf stM }
  have inv : linuxResumeInv stM k 0 := by
    refine ⟨?_, ?_, rfl, st_linuxCfg, dataBacked⟩
    · unfold ResumeBase; decide +kernel
    · intro va e _
      exact ⟨fullRegion, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have cpu : ChipConfAt stM := by
    obtain ⟨⟨pe, h⟩, sve⟩ := (IsaWitness.Chip.GB10.matchesChipFull_iff stM.regs).mp st_matched
    exact EntryPlatform.chipAt (s := stM) pe h sve (by constructor <;> decide +kernel) census
  have host := EntryPlatform.hostAt (s := stM) st_matched inv.1.1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have placed : 0 ∈ d.placement.cpus := by
    change 0 ∈ V1.v1Placement.cpus
    decide +kernel
  have here : d.chip.onCore 0 stM := ⟨st_matched, st_idView⟩
  have off : ModelEmulatorOff stM := by unfold ModelEmulatorOff; decide +kernel
  exact ⟨k, inv, cpu, host, st_quiet, placed, here, off,
    os_resume_chip d inv cpu st_quiet placed here off, resumeAlignment inv cpu host⟩

end CertiFFI.Programs.Signer.Runtime.T3
