/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVUser
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVResident
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSeal
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSeq
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVWindow
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvQuietIsolation
public import OSWitness.Standard.V1CallLinuxA
public import CertiFFI.Card.OS.Standard.V1CallStep

open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
set_option autoImplicit false

/-- `TrustV`'s per-view body: at every card entry of the view `ys`/`ks` of run `x`, the entry
conditions, the window conditions and the own-step law (Doug B). -/
abbrev TrustVBody (vvar vdso : OSWitness.Machine.VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (F : OSWitness.Machine.VA → Prop) (base lb : BitVec 64)
    (img : Image) (sealOff : Nat)
    (x : RealRun) (ys : List State) (ks : List OSWitness.Linux.LinuxK) : Prop :=
    ∀ (i0 : Nat) (s0 : State) (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
      prevState x main ys i0 = some s0 → s0.regs.PSTATE.EL = 0#2 →
      CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s0) →
      Sealed lb sealOff (userSide s0) →
      (∀ k, ks[i0]? = some k → LinuxQuiet (tidOf main) F k (userSide s0) ∧
        RseqCsIsolated (tidOf main) k) ∧
      (∀ i s, InWindow x main ys i0 ret i → prevState x main ys i = some s →
        s.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb s ∧ ResidentX base pa pb s) ∧
      (∀ i s s' k k', i0 ≤ i → InWindow x main ys i0 ret (i + 1) →
        prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
        ks[i + 1]? = some k' →
        OwnStepW (OSWitness.Linux.linuxOS vvar vdso fa)
          (fun k s kp p => p.regs.PSTATE.EL = 0#2 →
            CardEntryS base pa pb p ∧ ResidentX base pa pb p ∧
            ViewKept (OSWitness.Linux.linuxOS vvar vdso fa) F k (userSide s) kp (userSide p))
          real D (tidOf main) k s k' s')

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
