/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.RunTrust
public import CertiFFI.Card.OS.MemLink.Interface
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParams
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.StartSealL
public import OSWitness.Deploy.MemLink.Interface

@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.MemModel
open IsaWitness.Std (State)
open IsaWitness.Std.UserView

variable {vvar vdso : VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}

/-- The relocated image fixes all program-specific predicates in the run contract. -/
def runImage (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (I : CardImage) (lb : VA) : Run.Image (linuxOS vvar vdso fa) AllocLayout where
  sealRet := I.sealRet lb
  marked := Sealed lb I.sealOff
  alloc := SealAlloc
  body := fun tidOf main => TrustBodyRun vvar vdso fa tidOf main (I.F lb) (I.base lb) lb I.img I.sealOff

/-- Common M5 inputs. The position is computed from the recorded cycles and
the image's seal return. The no-entry guard covers every real index when
the position is absent. In the other case StartSeal guards the prefix. -/
abbrev RunConditions (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (main : Nat)
    (I : CardImage) (lb : VA) (C : ChipMemConfig) (P : CycleProj) : Prop :=
  Run.RunConditions (linuxOS vvar vdso fa) real D main
    (runImage vvar vdso fa I lb) C P

/-- Component inputs. StartSeal carries the prefix, the seal-time facts
and the body on the suffix chosen by this link. The whole launch view
is trusted only for a run which never reaches the return. -/
abbrev RunTrust (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (I : CardImage) (lb : VA) (C : ChipMemConfig) (P : CycleProj)
    (SealK : LinuxK → Prop) (AL : AllocLayout) : Prop :=
  Run.RunTrust (linuxOS vvar vdso fa) real D tidOf main
    (runImage vvar vdso fa I lb) C P SealK AL

/-- Launch-bound inputs. In both arms the pin is inside the existential
for the very view used to reach the card. -/
abbrev RunTrustL (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (I : CardImage) (lb : VA) (C : ChipMemConfig) (P : CycleProj)
    (SealK : LinuxK → Prop) (AL : AllocLayout)
    (entryPC : VA) (AtLaunch : LinuxK → State → Prop) : Prop :=
  Run.RunTrustL (linuxOS vvar vdso fa) real D tidOf main
    (runImage vvar vdso fa I lb) C P SealK AL entryPC AtLaunch

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
