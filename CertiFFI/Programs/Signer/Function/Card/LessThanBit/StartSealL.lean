/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Card.OS.MemLink.RunTrustProof
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.StartSealLDefs

public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SuffixBody

/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.StartSealL

D2311 SP/C2 (splice-eb69 sync, 2026-12-17): `StartSeal` with the launch pin `LaunchPin` on the SAME
prefix view (the same `k0`, `ys`, `ksp` of `StartSeal`'s existential), for `trustVL_of_splice`.
Definitions and projections only. No premise, no axiom.
-/

open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard
open OSWitness.Deploy

section
variable {vvar vdso : OSWitness.Machine.VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {F : OSWitness.Machine.VA → Prop} {base lb : BitVec 64}
  {img : Image} {sealOff : Nat} {SealK : OSWitness.Linux.LinuxK → Prop} {AL : AllocLayout}
  {entryPC : OSWitness.Machine.VA} {AtLaunch : OSWitness.Linux.LinuxK → State → Prop}
  {x : RealRun} {s0 : State} {kS : OSWitness.Linux.LinuxK} {seq : List RunStep}
  {ks : List OSWitness.Linux.LinuxK}

/-- Dropping the pin gives `StartSeal`. -/
theorem startSeal_of_L
    (h : StartSealL vvar vdso fa real D tidOf main F base lb img sealOff SealK AL entryPC AtLaunch
      x s0 kS seq ks) :
    StartSeal vvar vdso fa real D tidOf main F base lb img sealOff SealK AL x s0 kS seq ks :=
  CertiFFI.Card.OS.MemLink.Run.forgetPin h

/-- The `unpack` shape of `trustVL_of_splice` (splice-eb69 be3a699e): the prefix existential with the
pin last, and the card body. -/
theorem startSealL_unpack
    (h : StartSealL vvar vdso fa real D tidOf main F base lb img sealOff SealK AL entryPC AtLaunch
      x s0 kS seq ks) :
    (∃ k0 ys kp, PrefixView (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x s0 k0 ys kp ∧
        kp.getLast? = some kS ∧
        ys.length + (threadStates seq main).length = (x.states main).length ∧
        (∀ i s, i < ys.length → prevState x main ys i = some s → ¬ Sealed lb sealOff (userSide s)) ∧
        LaunchPin vvar vdso fa main entryPC AtLaunch x k0 ys kp) ∧
      TrustBodyRun vvar vdso fa tidOf main F base lb img sealOff s0 seq ks :=
  ⟨h.2.2.1, h.2.2.2⟩

/-- `StartSeal` plus a pin on its own prefix view gives `StartSealL`. -/
theorem startSealL_of
    (hK : SealK kS) (hA : SealAlloc AL (userSide s0))
    (hpre : ∃ k0 ys ksp, PrefixView (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x s0 k0 ys ksp ∧
      ksp.getLast? = some kS ∧
      ys.length + (threadStates seq main).length = (x.states main).length ∧
      (∀ i s, i < ys.length → prevState x main ys i = some s → ¬ Sealed lb sealOff (userSide s)) ∧
      LaunchPin vvar vdso fa main entryPC AtLaunch x k0 ys ksp)
    (hb : TrustBodyRun vvar vdso fa tidOf main F base lb img sealOff s0 seq ks) :
    StartSealL vvar vdso fa real D tidOf main F base lb img sealOff SealK AL entryPC AtLaunch
      x s0 kS seq ks :=
  ⟨hK, hA, hpre, hb⟩

end

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
