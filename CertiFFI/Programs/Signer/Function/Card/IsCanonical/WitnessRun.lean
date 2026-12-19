/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2State
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.WitnessFootprint
public import OSWitness.Standard.V1LaunchK
public import OSWitness.Standard.V1LaunchView

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
set_option autoImplicit false

/-- Synthetic kernel record immediately after exec, before rseq registration. -/
abbrev execW (tid : Nat) : OSWitness.Linux.LinuxK :=
  V1LaunchK.launchKFor CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.stS tid

theorem execW_unregistered (tid t : Nat) : (execW tid).rseqReg t = none := rfl

/-- Separate post-registration example. No execution connecting the two is asserted. -/
abbrev kW (tid : Nat) : OSWitness.Linux.LinuxK :=
  { execW tid with
    rseqReg := fun t => if t = tid then some (rseqW, 32, 0xd428bc00#32) else none }

theorem kW_registered (tid : Nat) :
    (kW tid).rseqReg tid = some (rseqW, 32, 0xd428bc00#32) := by
  simp [kW]

theorem kW_ne_execW (tid : Nat) : kW tid ≠ execW tid := by
  intro heq
  have h := kW_registered tid
  rw [heq, execW_unregistered] at h
  cases h

/-- The zero-step view uses the unregistered record throughout. -/
abbrev runW (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (tid main : Nat) :
    RealRun :=
  V1LaunchView.launchRun (OSWitness.Linux.linuxOS vvar vdso fa) CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.stS (execW tid) main

end CertiFFI.Programs.Signer.Function.Card.IsCanonical.Witness
