/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.ReachedStep

/-! Single-step trust on a card entry with a non-entry successor. -/
open IsaWitness.Std.UserView.Abi (Image)
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.Reached
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open OSWitness.Linux (linuxOS LinuxK)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open IsaWitness.Std.UserView.Abi (Image)
open T3 (runN)

theorem body {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main : Nat} {F : VA → Prop} {base lb pa pb : BitVec 64}
    {img : IsaWitness.Std.UserView.Abi.Image} {sealOff : Nat} {s t : State} {k : LinuxK}
    {a0 a1 a2 a3 b0 b1 b2 b3 ret : BitVec 64}
    (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hq : LinuxQuiet (tidOf main) F k (userSide s)) (hi : RseqCsIsolated (tidOf main) k)
    (hs : CardEntryS base pa pb s) (hr : ResidentX base pa pb s)
    (h : SailCycleV42 Rat s t) (ht : t.regs.PSTATE.EL = 0#2)
    (hn : (CertiFFI.Card.OS.Standard.abiView (userSide t)).pc ≠ base)
    (hts : CardEntryS base pa pb t) (htr : ResidentX base pa pb t) :
    TrustVBody vvar vdso fa Rat D tidOf main F base lb img sealOff
      (runN main s [t] ((linuxOS vvar vdso fa).Output k)) [t] [k,k] := by
  intro i0 p _ _ _ _ _ _ _ _ x y _ hp he hu _
  rcases boundary hp with ⟨rfl, ep⟩ | ⟨_, ep⟩
  · subst p
    have hx := hu.x0.symm.trans hU.x0
    have hy := hu.x1.symm.trans hU.x1
    subst x y
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      cases ha
      exact ⟨hq, hi⟩
    · intro i u _ hu' _
      rcases boundary hu' with ⟨_, eu⟩ | ⟨_, eu⟩
      · subst u; exact ⟨hs, hr⟩
      · subst u; exact ⟨hts, htr⟩
    · intro i u v a b _ _ hu' hv ha hb
      obtain ⟨_, eu, ev, ea, eb⟩ := stepIndex (O := linuxOS vvar vdso fa) hu' hv ha hb
      subst u v a b
      refine cycleW (O := linuxOS vvar vdso fa) (D := D) (k := k)
        (tidOf := tidOf) (main := main) h he ht ?_
      exact fun _ => ⟨hs, hr, viewKept_refl _ _ _ _⟩
  · subst p
    exact (hn hu.pc).elim

end CertiFFI.Programs.Signer.Runtime.Reached
