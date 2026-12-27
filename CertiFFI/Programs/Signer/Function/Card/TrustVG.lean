/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.TrustVGDefs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV
/-!
# CertiFFI.Programs.Signer.Function.Card.TrustVG (Doug 00:14Z: the TrustV family)

`TrustVGBody`: the window-form deployment premise of `TrustVBody` (l6-prove, 227be02), with the
card's entry data abstracted.
* `E` is the card's entry data, `Entry e u` its user-side entry facts, and `retOf e` its return
  address (which closes the window).
* `F e` is the caller-visible footprint, per entry. A card whose argument is a heap object has no
  static footprint.
* `Sys e s` holds the system-side facts at every EL0 state of the window. For lessThanBit these
  are `CardEntryS ∧ ResidentX`.
`TrustVGP` is the one-`∃` trusted view with a per-view fact `L` (the launch pin), as `TrustVP`.

`trustVP_iff_trustVGP`: lessThanBit's `TrustVP` is `TrustVGP` at its own instance (the 11-tuple
entry, `CardEntryU`, the static `F`, `CardEntryS ∧ ResidentX`). `TrustV`, `TrustVP` and `TrustVL`
are unchanged (row D-TRUSTV keeps its constant and hash).
-/
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Deploy CertiFFI.Card.Rules.Std.UserView.Abi

namespace CertiFFI.Programs.Signer.Function.Card.TrustVG
set_option autoImplicit false

/-- `OwnStepW` is monotone in its env-chain condition. -/
theorem ownStepW_mono {O : OSContract} {P P' : O.K → State → O.K → State → Prop} {real : Type}
    [SailReal real] {D : DeploymentConstraints O} {tid : O.Tid} {k k' : O.K} {s s' : State}
    (hPP : ∀ k s kp p, P k s kp p → P' k s kp p) (h : OwnStepW O P real D tid k s k' s') :
    OwnStepW O P' real D tid k s k' s' := by
  obtain ⟨kp, p, he, hP, hr⟩ := h
  exact ⟨kp, p, he, hPP _ _ _ _ hP, hr⟩

/-- **lessThanBit is the family's instance**: its `TrustVP` is `TrustVGP` at the uncurried entry,
the static `F`, and `CardEntryS ∧ ResidentX`. -/
theorem trustVP_iff_trustVGP (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat)
    (L : RealRun → OSWitness.Linux.LinuxK → List State → List OSWitness.Linux.LinuxK → Prop) :
    TrustVP vvar vdso fa real D tidOf main F base lb img sealOff L ↔
      TrustVGP vvar vdso fa real D tidOf main lb sealOff (ltbEntry base lb img)
        (fun e => e.2.2.2.2.2.2.2.2.2.2) (fun _ => F) (ltbSys base) L := by
  constructor
  · intro h x hx
    obtain ⟨k0, ys, ks, hV, hL, hT⟩ := h x hx
    refine ⟨k0, ys, ks, hV, hL, fun i0 s0 e hp hel hE hS => ?_⟩
    obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, pa, pb, ret⟩ := e
    obtain ⟨h1, h2, h3⟩ := hT i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hp hel hE hS
    exact ⟨h1, h2, fun i s s' k k' a b c d f g => ownStepW_mono
      (fun _ _ _ _ hP he => ⟨⟨(hP he).1, (hP he).2.1⟩, (hP he).2.2⟩) (h3 i s s' k k' a b c d f g)⟩
  · intro h x hx
    obtain ⟨k0, ys, ks, hV, hL, hT⟩ := h x hx
    refine ⟨k0, ys, ks, hV, hL, fun i0 s0 a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hp hel hE hS => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hT i0 s0 (a0, a1, a2, a3, b0, b1, b2, b3, pa, pb, ret) hp hel hE hS
    exact ⟨h1, h2, fun i s s' k k' a b c d f g => ownStepW_mono
      (fun _ _ _ _ hP he => ⟨(hP he).1.1, (hP he).1.2, (hP he).2⟩) (h3 i s s' k k' a b c d f g)⟩

end CertiFFI.Programs.Signer.Function.Card.TrustVG
