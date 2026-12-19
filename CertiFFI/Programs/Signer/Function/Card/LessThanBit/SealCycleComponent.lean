/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CardGeneric
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVLNC

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.MemModel
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
  {I : CardImage} {lb : VA} {C : ChipMemConfig} {P : CycleProj}
  {SealK : LinuxK → Prop} {AL : AllocLayout}
  {entryPC : VA} {AtLaunch : LinuxK → State → Prop}
  {real : Type} [Sail.SailReal real]

/-- Forget only the launch pin. On a hit keep all four suffix witnesses.
On a miss keep the entire launch view including its kernel list. -/
theorem RunTrustL.toRunTrust
    (h : RunTrustL real D tidOf main I lb C P SealK AL entryPC AtLaunch) :
    RunTrust real D tidOf main I lb C P SealK AL := by
  refine ⟨h.toRunConditions,?_,?_⟩
  · intro x hx n c hit obs single
    obtain ⟨kS,seq,ks,kf,start,rest⟩ := h.link x hx n c hit obs single
    exact ⟨kS,seq,ks,kf,startSeal_of_L start,rest⟩
  · intro x hx miss
    obtain ⟨k0,ys,ks,view,_⟩ := h.preNone x hx miss
    exact ⟨k0,ys,ks,view⟩

/-- Weaken the launched result only downstream of the full body proof. -/
theorem RunTrustL.trustVLNC
    (h : RunTrustL real D tidOf main I lb C P SealK AL entryPC AtLaunch) :
    Deploy.TrustVLNC vvar vdso fa real D tidOf main (I.F lb) (I.base lb) lb I.img
      I.sealOff entryPC AtLaunch :=
  Deploy.trustVLNC_of_trustVL vvar vdso fa real D tidOf main _ _ _ _ _ _ _ h.trustVL

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
end
