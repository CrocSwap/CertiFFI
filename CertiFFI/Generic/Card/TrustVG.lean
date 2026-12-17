/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.TrustV
/-!
# CertiFFI.Generic.Card.TrustVG (Doug 00:14Z: the TrustV family)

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
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Deploy CertiFFI.Generic.Card.LessThanBit

namespace CertiFFI.Generic.Card.TrustVG
set_option autoImplicit false

/-- **The TrustV family's per-view body**: `TrustVBody`'s three conjuncts (LinuxQuiet and rseq
isolation at entry; `Sys` at every EL0 state of the window; every own step's env chains keep `Sys`
at an EL0 endpoint and `F` in view) for every post-seal entry `e`. -/
def TrustVGBody (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (lb : BitVec 64) (sealOff : Nat) {E : Type}
    (Entry : E → UserSide → Prop) (retOf : E → OSWitness.Machine.VA)
    (F : E → OSWitness.Machine.VA → Prop) (Sys : E → State → Prop)
    (x : RealRun) (ys : List State) (ks : List OSWitness.Linux.LinuxK) : Prop :=
  ∀ (i0 : Nat) (s0 : State) (e : E),
    prevState x main ys i0 = some s0 → s0.regs.PSTATE.EL = 0#2 →
    Entry e (userSide s0) → Sealed lb sealOff (userSide s0) →
    (∀ k, ks[i0]? = some k → LinuxQuiet (tidOf main) (F e) k (userSide s0) ∧
      RseqCsIsolated (tidOf main) k) ∧
    (∀ i s, InWindow x main ys i0 (retOf e) i → prevState x main ys i = some s →
      s.regs.PSTATE.EL = 0#2 → Sys e s) ∧
    (∀ i s s' k k', i0 ≤ i → InWindow x main ys i0 (retOf e) (i + 1) →
      prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
      ks[i + 1]? = some k' →
      OwnStepW (OSWitness.Linux.linuxOS vvar vdso fa)
        (fun k s kp p => p.regs.PSTATE.EL = 0#2 →
          Sys e p ∧ ViewKept (OSWitness.Linux.linuxOS vvar vdso fa) (F e) k (userSide s) kp
            (userSide p))
        real D (tidOf main) k s k' s')

/-- **The TrustV family, one trusted view** with the per-view fact `L` (`TrustVP`'s shape). -/
def TrustVGP (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (lb : BitVec 64) (sealOff : Nat) {E : Type}
    (Entry : E → UserSide → Prop) (retOf : E → OSWitness.Machine.VA)
    (F : E → OSWitness.Machine.VA → Prop) (Sys : E → State → Prop)
    (L : RealRun → OSWitness.Linux.LinuxK → List State → List OSWitness.Linux.LinuxK → Prop) :
    Prop :=
  ∀ x, D.Executes x → ∃ (k0 : OSWitness.Linux.LinuxK) (ys : List State)
      (ks : List OSWitness.Linux.LinuxK),
    CertiFFI.Generic.Card.LessThanBit.SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D
      tidOf
      main x k0 ys ks ∧
    L x k0 ys ks ∧ TrustVGBody vvar vdso fa real D tidOf main lb sealOff Entry retOf F Sys x ys ks

/-- `OwnStepW` is monotone in its env-chain condition. -/
theorem ownStepW_mono {O : OSContract} {P P' : O.K → State → O.K → State → Prop} {real : Type}
    [SailReal real] {D : DeploymentConstraints O} {tid : O.Tid} {k k' : O.K} {s s' : State}
    (hPP : ∀ k s kp p, P k s kp p → P' k s kp p) (h : OwnStepW O P real D tid k s k' s') :
    OwnStepW O P' real D tid k s k' s' := by
  obtain ⟨kp, p, he, hP, hr⟩ := h
  exact ⟨kp, p, he, hPP _ _ _ _ hP, hr⟩

/-- lessThanBit's entry data: the limbs `a0..a3`, `b0..b3`, the object pointers and the return
address. -/
abbrev LtbEntry : Type :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- lessThanBit's `Entry` (`CardEntryU`, uncurried). -/
abbrev ltbEntry (base lb : BitVec 64) (img : Image) (e : LtbEntry) (u : UserSide) : Prop :=
  CardEntryU e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
    e.2.2.2.2.2.2.2.1 base e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 lb img u

/-- lessThanBit's `Sys`: `CardEntryS ∧ ResidentX` over its two objects. -/
abbrev ltbSys (base : BitVec 64) (e : LtbEntry) (s : State) : Prop :=
  CardEntryS base e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 s ∧
    ResidentX base e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 s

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

end CertiFFI.Generic.Card.TrustVG
