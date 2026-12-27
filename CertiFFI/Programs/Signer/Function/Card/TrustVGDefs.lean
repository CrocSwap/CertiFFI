/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV

open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.TrustVG
set_option autoImplicit false
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Deploy CertiFFI.Card.Rules.Std.UserView.Abi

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
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D
      tidOf
      main x k0 ys ks ∧
    L x k0 ys ks ∧ TrustVGBody vvar vdso fa real D tidOf main lb sealOff Entry retOf F Sys x ys ks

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

end CertiFFI.Programs.Signer.Function.Card.TrustVG
