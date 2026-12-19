/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessState
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessFootprint
public import OSWitness.Standard.V1LaunchK
public import OSWitness.Standard.V1LaunchView

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
set_option autoImplicit false

/-- The witness kernel state: sve-v's launch record for `stS` (nothing pending) with thread `tid`'s
rseq area registered at `rseqW` (length 32, arm64 `RSEQ_SIG` `0xd428bc00`), as after the
`rseq(R, 32, 0, SIG)` row (`LifeWitness.regK`). `LaunchK` does not read `rseqReg`. -/
abbrev kW (tid : Nat) : OSWitness.Linux.LinuxK :=
  { V1LaunchK.launchKFor CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS tid with
    rseqReg := fun t => if t = tid then some (rseqW, 32, 0xd428bc00#32) else none }

/-- The run that starts thread `main` at `stS` (kernel state `kW tid`) and stops there. -/
abbrev runW (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (tid main : Nat) :
    RealRun :=
  V1LaunchView.launchRun (OSWitness.Linux.linuxOS vvar vdso fa) CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness.stS (kW tid) main

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
