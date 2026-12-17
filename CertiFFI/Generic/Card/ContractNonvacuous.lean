/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.ContractCard
/-!
# CertiFFI.Generic.Card.ContractNonvacuous

Contract phase W4 (claim first; reviewer-2 / burn-3 review the statement before the proof): the
OPEN statement `contract_nonvacuous_claim`. One deployment, launcher and program for which
* every hypothesis of claims 2 and 4 holds together (D2049): `P.Ok`, `LaunchOK`, `FootprintOK`,
  `ProgBehaviour`, `Contract`;
* a real card entry on an execution's view, and the D2158 guard `NoCallSince (PredW …)` HOLDS over
  at least one EXECUTED step of the card window (`i0 < i`; reviewer-2 MED-1, burn-3 C1);
* the guard TRIPS at a real call of the same view: some actual step `j` has a `PredW`-good
  synchronous decomposition for the card window's predicate (burn-3 C2, the refutable direction).
At the closed instance (`real := Rat`), as claim 4.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.ContractCard
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine OSWitness.Contract
open OSWitness.Standard OSWitness.Deploy
open OSWitness.Linux (linuxOS)
open CertiFFI.Generic.Card.LessThanBit CertiFFI.Generic.Deploy

/-- **OPEN (W4).** The contract's premises are jointly satisfiable with a program's, and its guard
is non-vacuous in both directions on one real view. -/
def contract_nonvacuous_claim : Prop :=
  ∃ (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (L : Launcher) (b : VA) (P : CertiFFI.Generic.Abi.ProgramFacts) (F : VA → Prop),
    P.Ok ∧ LaunchOK b P ∧ FootprintOK vvar F ∧
    ProgBehaviour vvar vdso fa Rat D tidOf main L b P F ∧
    Contract vvar vdso fa Rat D tidOf main L
      (fun x k0 ys => LaunchPin vvar vdso fa main (b + BitVec.ofNat 64 P.entryOff)
        (ImageAtLaunchP vvar vdso fa b P) x k0 ys []) ∧
    ∃ (x : RealRun) (ys : List State) (ks : List OSWitness.Linux.LinuxK) (i0 : Nat) (s0 : State)
      (k : OSWitness.Linux.LinuxK),
      CardEntryAt vvar vdso fa Rat D tidOf main b P F x ys ks i0 s0 k ∧
      (∃ i, i0 < i ∧ InWindow x main ys i0 ((cardWin b P F).ret (userSide s0)) i ∧
        NoCallSince (linuxOS vvar vdso fa) Rat D (tidOf main)
          (PredW (linuxOS vvar vdso fa) (cardWin b P F) (userSide s0)) x main ys ks i0 i) ∧
      (∃ j s s' k1 k1', prevState x main ys j = some s ∧ ys[j]? = some s' ∧ ks[j]? = some k1 ∧
        ks[j + 1]? = some k1' ∧
        StepSyncP (linuxOS vvar vdso fa) Rat D (tidOf main)
          (PredW (linuxOS vvar vdso fa) (cardWin b P F) (userSide s0)) k1 s k1' s')

end CertiFFI.Generic.Card.ContractCard
