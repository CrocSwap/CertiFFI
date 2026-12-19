/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- Common M5 inputs. The position is computed from the recorded cycles and
the image's seal return. The no-entry guard covers every real index when
the position is absent. In the other case StartSeal guards the prefix. -/
structure RunConditions (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (main : Nat)
    (I : CardImage) (lb : VA) (C : ChipMemConfig) (P : CycleProj) : Prop where
  c2 : C2At (linuxOS vvar vdso fa) D C P
  isa : HwISAC (linuxOS vvar vdso fa) real D P
  range : CovRange (linuxOS vvar vdso fa) D P
  single : ExecSingleThread (linuxOS vvar vdso fa) D main
  guard : ∀ x, D.Executes x → sealPos P (I.sealRet lb) x = none →
    ∀ i s, prevState x main (x.states main) i = some s → ¬ Sealed lb I.sealOff (userSide s)

/-- Component inputs. StartSeal carries the prefix, the seal-time facts
and the body on the suffix chosen by this link. The whole launch view
is trusted only for a run which never reaches the return. -/
structure RunTrust (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (I : CardImage) (lb : VA) (C : ChipMemConfig) (P : CycleProj)
    (SealK : LinuxK → Prop) (AL : AllocLayout) : Prop
    extends RunConditions real D main I lb C P where
  link : TrustLinkFrom (linuxOS vvar vdso fa) real D tidOf P main (sealPos P (I.sealRet lb))
    (StartSeal vvar vdso fa real D tidOf main (I.F lb) (I.base lb) lb I.img I.sealOff SealK AL)
  preNone : ∀ x, D.Executes x → sealPos P (I.sealRet lb) x = none →
    ∃ k0 ys ks, SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks

/-- Launch-bound inputs. In both arms the pin is inside the existential
for the very view used to reach the card. -/
structure RunTrustL (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (I : CardImage) (lb : VA) (C : ChipMemConfig) (P : CycleProj)
    (SealK : LinuxK → Prop) (AL : AllocLayout)
    (entryPC : VA) (AtLaunch : LinuxK → State → Prop) : Prop
    extends RunConditions real D main I lb C P where
  link : TrustLinkFrom (linuxOS vvar vdso fa) real D tidOf P main (sealPos P (I.sealRet lb))
    (StartSealL vvar vdso fa real D tidOf main (I.F lb) (I.base lb) lb I.img I.sealOff
      SealK AL entryPC AtLaunch)
  preNone : ∀ x, D.Executes x → sealPos P (I.sealRet lb) x = none →
    ∃ k0 ys ks, SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0 ys ks ∧
      LaunchPin vvar vdso fa main entryPC AtLaunch x k0 ys ks

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
