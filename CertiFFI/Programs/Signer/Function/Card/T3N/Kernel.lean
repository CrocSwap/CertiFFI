/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.T3N.KernelDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunchOff
public import OSWitness.Standard.V1LaunchK
public import OSWitness.Standard.V1LaunchView
/-!
# The T3N launch kernel side (D2469/D2470 T3, piece N5)

The kernel record and launch facts for the never-sealing arm's launch state
`IsaWitness.Release.Export.T3NLaunch.launch`:
- `k0 st tid`: sve-v's launch record `V1LaunchK.launchKFor launch tid` (one thread, empty output on
  fds 1 and 2, complete auxv, PAC keys `launch`'s), with stored content `st`. The program supplies
  `st`: the signer image off the resident page (`ImageAtLaunch`).
- `init_k0`: Linux's launch admits `launch` with `k0 st tid` (registers zero but PC/SP; ResumeBase;
  BTYPE 0; DIT 0; SSBS 1).
- `launchCfgK_k0`: v1's launch configuration (dumpable, no filters, nothing blocked or ignored).
- `envChain_k0`: the terminal env chain, `k0, s ⇝ k0, s` (identity hardware-flag `EnvStep`), for
  `v1Deploy`.
- `output_k0`: the output is empty.
Generic: no program names; the image content is a parameter.
-/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.T3N
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch (launch)
set_option autoImplicit false

private theorem launchRegs :
    OSWitness.Linux.LaunchRegs (userRegs launch) (V1LaunchK.launchAuxv (userRegs launch).pc) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun _ => V1LaunchK.launchAuxv_entry _⟩

private theorem resumeBase : ResumeBase launch := by unfold ResumeBase; decide +kernel

private theorem dit : launch.regs.PSTATE.DIT = 0#1 := by decide +kernel

theorem launchK_k0 (st : VA → Option (BitVec 8)) (tid : Nat) :
    OSWitness.Linux.LaunchK (k0 st tid) tid :=
  V1LaunchK.launchKFor_launchK launch tid

/-- **The launch**: Linux's launch admits `launch` with `k0 st tid`. -/
theorem init_k0 (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (st : VA → Option (BitVec 8)) (tid : Nat) :
    (OSWitness.Linux.linuxOS vvar vdso fa).launch.init launch (k0 st tid) tid :=
  ⟨launchRegs, launchK_k0 st tid, resumeBase, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch.btype, dit,
    Or.inr CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch.ssbs_launch, rfl⟩

/-- v1's launch configuration holds at `k0`. -/
theorem launchCfgK_k0 (path : List UInt8) (fp : IsaWitness.Std.State → List Buffer)
    (st : VA → Option (BitVec 8)) (tid : Nat) :
    LaunchCfgK (OSWitness.Deploy.V1.v1LaunchCfg path fp) (k0 st tid) tid :=
  V1LaunchK.launchKFor_launchCfgK path fp launch tid

/-- **The terminal env chain** under `v1Deploy`: `k0, s ⇝ k0, s`. -/
theorem envChain_k0 (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (path : List UInt8) (fp : IsaWitness.Std.State → List Buffer) (chip agree mt)
    (E : RealRun → Prop) (st : VA → Option (BitVec 8)) (tid : Nat) (s : IsaWitness.Std.State) :
    EnvChain (OSWitness.Linux.linuxOS vvar vdso fa)
      (OSWitness.Deploy.V1.v1Deploy (OSWitness.Linux.linuxOS vvar vdso fa) path fp chip agree mt E)
      tid (k0 st tid) s (k0 st tid) s :=
  V1LaunchView.envChain_one (O := OSWitness.Linux.linuxOS vvar vdso fa)
    (D := OSWitness.Deploy.V1.v1Deploy _ path fp chip agree mt E) fun _ _ _ _ _ h =>
    V1LaunchView.v1Deploy_envStep (OSWitness.Linux.linuxOS vvar vdso fa) path fp chip agree mt E h

/-- The output at `k0` is empty. -/
theorem output_k0 (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (st : VA → Option (BitVec 8)) (tid : Nat) :
    (OSWitness.Linux.linuxOS vvar vdso fa).Output (k0 st tid) = ([], []) := rfl

end CertiFFI.Programs.Signer.Function.Card.T3N
