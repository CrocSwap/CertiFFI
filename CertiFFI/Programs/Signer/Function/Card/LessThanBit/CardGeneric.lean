/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.RunTrust
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSOfLink
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVOfSplice
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitClose

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.MemModel
open IsaWitness.Std (State)
open IsaWitness.Std.UserView

variable {vvar vdso : VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}

open CertiFFI.Card

variable {SealK : LinuxK → Prop} {AL : AllocLayout}

/-- Convert the run assumptions to the component premise. The chip and
residency fields remain in CardEntryS and ResidentX in StartSeal. -/
theorem RunTrust.trustV {I : CardImage} {lb : VA} {C : ChipMemConfig} {P : CycleProj}
    {real : Type} [Sail.SailReal real] (h : RunTrust real D tidOf main I lb C P SealK AL) :
    TrustV vvar vdso fa real D tidOf main (I.F lb) (I.base lb) lb I.img I.sealOff :=
  trustV_of_splice (trustVS_of_link h.c2 h.isa h.range h.link h.single) h.preNone h.guard

/-- Keep the launch pin on the same view, even in the no-seal arm. -/
theorem RunTrustL.trustVL {I : CardImage} {lb : VA} {C : ChipMemConfig} {P : CycleProj}
    {entryPC : VA} {AtLaunch : LinuxK → State → Prop}
    {real : Type} [Sail.SailReal real]
    (h : RunTrustL real D tidOf main I lb C P SealK AL entryPC AtLaunch) :
    TrustVL vvar vdso fa real D tidOf main (I.F lb) (I.base lb) lb I.img I.sealOff entryPC AtLaunch :=
  trustVL_of_splice (fun _ _ _ _ _ hs => startSealL_unpack hs)
    (trustVS_of_link h.c2 h.isa h.range h.link h.single) h.preNone h.guard

/-- M5 component: the existing closed CardLtbV1F, empty writes and depth zero. -/
theorem card_generic (I : CardImage) (lb : VA) (C : ChipMemConfig) (P : CycleProj)
    (low : CertiFFI.Card.LowHalfFootprint (I.F lb))
    (h : RunTrust Rat D tidOf main I lb C P SealK AL) :
    type_of% (LessThanBitClose.card_v1C'_closed (I.base lb) lb I.img I.sealOff low h.trustV) :=
  LessThanBitClose.card_v1C'_closed (I.base lb) lb I.img I.sealOff low h.trustV

/-- M5 launched: the existing closed CardLtbV1Launched with the same frame. -/
theorem card_generic_launched (I : CardImage) (lb : VA) (C : ChipMemConfig) (P : CycleProj)
    {entryPC : VA} {AtLaunch : LinuxK → State → Prop}
    (low : CertiFFI.Card.LowHalfFootprint (I.F lb))
    (h : RunTrustL Rat D tidOf main I lb C P SealK AL entryPC AtLaunch) :
    type_of% (LessThanBitClose.card_v1C'_launched_closed (I.base lb) lb I.img I.sealOff low
      h.trustVL) :=
  LessThanBitClose.card_v1C'_launched_closed (I.base lb) lb I.img I.sealOff low h.trustVL

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
