/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.Contract
public import CertiFFI.Programs.Signer.Function.Card.TrustVG
/-!
# CertiFFI.Deploy.TrustVGNC (row V; Doug D2102 D2, D2158 guard (i'))

The TrustV family (`TrustVGBody`, per-entry data `E`) in contract scope, as DEFINITIONS ONLY:
* `PredTG`: `TrustVGBody`'s un-gated env predicate at entry `e` (the family's `PredT`).
* `TrustVGBodyNC`: `TrustVGBody` with clauses (2) and (3) guarded by
  `NoCallSince (PredTG … e)` (as `TrustVBodyNC` for lessThanBit). Clause (1) is unchanged.
* `TrustVGPNC`: `TrustVGP` with the non-call body.
* `gWin`: the per-entry window of the family: entry `Entry e ∧ Sealed`, return `retOf e`, the
  read / fetch / write sets `Rd e`, `Rx e`, `Rw e` and footprint `F e`, constant in the entry user
  side (the entry data `e` already fixes them).
* `GEntryAt`, `GAdmissible`: a post-seal family entry on a valid view, and the program-side
  obligation that the family's window is `Admissible` there (the family form of
  `admissible_of_behaviour_claim`'s conclusion).
* `GRepack`: the contract's system and range facts give the family's `Sys` (the family form of
  `cardEntryS_of_contract_claim`).
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit

/-- `TrustVGBody`'s un-gated env predicate at entry `e` (D2158: the guard's `Pred` on the family's
trust side). -/
def PredTG (O : OSContract) {E : Type} (F : E → VA → Prop) (Sys : E → State → Prop) (e : E)
    (k : O.K) (s : State) (kp : O.K) (p : State) : Prop :=
  p.regs.PSTATE.EL = 0#2 → Sys e p ∧ ViewKept O (F e) k (userSide s) kp (userSide p)

/-- `TrustVGBody` with clauses (2) and (3) guarded by `NoCallSince (PredTG … e)` (Doug D2 / D2158,
contract scope). -/
def TrustVGBodyNC (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (lb : BitVec 64) (sealOff : Nat) {E : Type}
    (Entry : E → UserSide → Prop) (retOf : E → VA) (F : E → VA → Prop) (Sys : E → State → Prop)
    (x : RealRun) (ys : List State) (ks : List OSWitness.Linux.LinuxK) : Prop :=
  let O := OSWitness.Linux.linuxOS vvar vdso fa
  ∀ (i0 : Nat) (s0 : State) (e : E),
    prevState x main ys i0 = some s0 → s0.regs.PSTATE.EL = 0#2 →
    Entry e (userSide s0) → Sealed lb sealOff (userSide s0) →
    (∀ k, ks[i0]? = some k → LinuxQuiet (tidOf main) (F e) k (userSide s0) ∧
      RseqCsIsolated (tidOf main) k) ∧
    (∀ i s, InWindow x main ys i0 (retOf e) i → prevState x main ys i = some s →
      s.regs.PSTATE.EL = 0#2 →
      NoCallSince O real D (tidOf main) (PredTG O F Sys e) x main ys ks i0 i → Sys e s) ∧
    (∀ i s s' k k', i0 ≤ i → InWindow x main ys i0 (retOf e) (i + 1) →
      prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
      ks[i + 1]? = some k' →
      NoCallSince O real D (tidOf main) (PredTG O F Sys e) x main ys ks i0 i →
      OwnStepW O (PredTG O F Sys e) real D (tidOf main) k s k' s')

/-- `TrustVGP` with the non-call body. -/
def TrustVGPNC (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (lb : BitVec 64) (sealOff : Nat) {E : Type}
    (Entry : E → UserSide → Prop) (retOf : E → VA) (F : E → VA → Prop) (Sys : E → State → Prop)
    (L : RealRun → OSWitness.Linux.LinuxK → List State → List OSWitness.Linux.LinuxK → Prop) :
    Prop :=
  ∀ x, D.Executes x → ∃ (k0 : OSWitness.Linux.LinuxK) (ys : List State)
      (ks : List OSWitness.Linux.LinuxK),
    Card.LessThanBit.SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main x k0
      ys ks ∧
    L x k0 ys ks ∧
    TrustVGBodyNC vvar vdso fa real D tidOf main lb sealOff Entry retOf F Sys x ys ks

/-- The family's window at entry `e`: constant in the entry user side. -/
def gWin (lb : BitVec 64) (sealOff : Nat) {E : Type} (Entry : E → UserSide → Prop)
    (retOf : E → VA) (Rd Rx Rw F : E → VA → Prop) (e : E) : WinSpec where
  entry u := Entry e u ∧ Sealed lb sealOff u
  ret _ := retOf e
  Rd _ := Rd e
  Rx _ := Rx e
  Rw _ := Rw e
  F _ := F e

/-- A post-seal family entry `e` at view index `i0` (state `s0`, record `k`) of a valid view of an
admitted run. -/
def GEntryAt (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (lb : BitVec 64) (sealOff : Nat) {E : Type}
    (Entry : E → UserSide → Prop) (x : RealRun) (ys : List State)
    (ks : List OSWitness.Linux.LinuxK) (i0 : Nat) (s0 : State) (k : OSWitness.Linux.LinuxK)
    (e : E) : Prop :=
  D.Executes x ∧
    (∃ k0, Card.LessThanBit.SeqViewV1Data (OSWitness.Linux.linuxOS vvar vdso fa) real D tidOf main
      x k0 ys ks) ∧
    prevState x main ys i0 = some s0 ∧ s0.regs.PSTATE.EL = 0#2 ∧ ks[i0]? = some k ∧
    Entry e (userSide s0) ∧ Sealed lb sealOff (userSide s0)

/-- The program-side obligation (family form): at every post-seal family entry the family's
window is `Admissible` under the launcher `L`. -/
def GAdmissible (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (L : Launcher) (lb : BitVec 64) (sealOff : Nat) {E : Type}
    (Entry : E → UserSide → Prop) (retOf : E → VA) (Rd Rx Rw F : E → VA → Prop) : Prop :=
  ∀ x ys ks i0 s0 k e,
    GEntryAt vvar vdso fa real D tidOf main lb sealOff Entry x ys ks i0 s0 k e →
    Admissible vvar L (gWin lb sealOff Entry retOf Rd Rx Rw F e) (tidOf main) k s0

/-- The repack (family form): the contract's system facts and entry `e`'s range facts give
`Sys e`. -/
def GRepack {E : Type} (Rd Rx Rw : E → VA → Prop) (Sys : E → State → Prop) : Prop :=
  ∀ e s, SysCfgR s → SysCfgM s → RangeOK (Rd e) (Rx e) (Rw e) s → Sys e s

end CertiFFI.Programs.Signer.Function.Deploy
