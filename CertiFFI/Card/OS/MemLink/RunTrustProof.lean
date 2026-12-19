/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.RunTrust

public section
namespace CertiFFI.Card.OS.MemLink.Run
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {SealK : O.K → Prop}
  {entryPC : VA} {AtLaunch : O.K → State → Prop}

/-- Drop the pin on the same prefix, keeping both endpoint records. -/
theorem forgetPin {marked alloc : UserSide → Prop} {body : State → List RunStep → List O.K → Prop}
    {x : RealRun} {s0 : State} {kS : O.K} {seq : List RunStep} {ks : List O.K}
    (h : StartSealL O real D tidOf main marked SealK alloc body entryPC AtLaunch x s0 kS seq ks) :
    StartSeal O real D tidOf main marked SealK alloc body x s0 kS seq ks := by
  obtain ⟨hK, hA, ⟨k0, ys, ksp, hp, hl, hn, hu, _⟩, hb⟩ := h
  exact ⟨hK, hA, ⟨k0, ys, ksp, hp, hl, hn, hu⟩, hb⟩

/-- Preserve the selected suffix on a hit and the entire view on a miss. -/
theorem forgetLaunch {Layout : Type} {I : Image O Layout} {AL : Layout}
    {C : ChipMemConfig} {P : CycleProj}
    (h : RunTrustL O real D tidOf main I C P SealK AL entryPC AtLaunch) :
    RunTrust O real D tidOf main I C P SealK AL := by
  refine ⟨h.toRunConditions, ?_, ?_⟩
  · intro x hx n c hit obs single
    obtain ⟨kS, seq, ks, kf, start, rest⟩ := h.link x hx n c hit obs single
    exact ⟨kS, seq, ks, kf, forgetPin start, rest⟩
  · intro x hx miss
    obtain ⟨k0, ys, ks, view, _⟩ := h.preNone x hx miss
    exact ⟨k0, ys, ks, view⟩

end CertiFFI.Card.OS.MemLink.Run
