/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.RunTrust
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVDefs

open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
set_option autoImplicit false

/-- The launch pin on a view: if the run's launch PC is `entryPC`, its launch state (view index 0,
kernel record `k0`) satisfies `AtLaunch` (signer: `ImageAtLaunch r`). -/
def LaunchPin (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (main : Nat)
    (entryPC : OSWitness.Machine.VA) (AtLaunch : OSWitness.Linux.LinuxK → State → Prop)
    (x : RealRun) (k0 : OSWitness.Linux.LinuxK) (ys : List State)
    (_ks : List OSWitness.Linux.LinuxK) : Prop :=
  CertiFFI.Card.OS.MemLink.Run.LaunchPin (OSWitness.Linux.linuxOS vvar vdso fa)
    main entryPC AtLaunch x k0 ys _ks

/-- **TrustVL** (fix (1), Doug): `TrustV` with the launch image binding INSIDE its trusted view:
the view `TrustV` asserts also pins the launch state (`LaunchPin … entryPC AtLaunch`). True of the
real run: the view whose `k0.stored` holds the file bytes of non-resident image pages. The pin is
forced for every image byte the run fetches or reads: a resolved fault keeps content (OSW
`Contract/Event.lean:162-164`, `FaultEvent .resolved`, with `content = u.mem <|> stored`,
`Contract/SpaceDefs.lean:27`), and the file is unmodified during the run (D-IMAGEUNMOD). -/
abbrev TrustVL (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat)
    (entryPC : OSWitness.Machine.VA) (AtLaunch : OSWitness.Linux.LinuxK → State → Prop) : Prop :=
  TrustVP vvar vdso fa real D tidOf main F base lb img sealOff
    (LaunchPin vvar vdso fa main entryPC AtLaunch)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
