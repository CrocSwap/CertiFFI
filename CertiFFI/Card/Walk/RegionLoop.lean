/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Region

/-! Generic sequential chain, counted-loop, do-while (split latch exit), and guarded-loop
combinators over `CertiFFI.Card.Walk.Region.Contract` (D2907 Stage B). Consumed by generated
`<Fn>Walk.lean` and `<Fn>Region.lean` modules so function owners supply only the math
invariants and postconditions. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.RegionLoop
open CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- Compose `n` consecutive `Region.Contract` steps along a PC schedule `pc : Nat → BitVec 64`
and state-indexed invariant `Inv : Nat → State → Prop`. -/
theorem contract_chain (E : Env) (pc : Nat → BitVec 64) (Inv : Nat → State → Prop) :
    ∀ n : Nat,
      (∀ i : Nat, i < n → Contract E (pc i) (pc (i + 1)) (Inv i) (Inv (i + 1))) →
      Contract E (pc 0) (pc n) (Inv 0) (Inv n)
  | 0, _ => Contract.refl E (pc 0) (Inv 0)
  | n + 1, h =>
    Contract.seq
      (contract_chain E pc Inv n fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h n (Nat.lt_succ_self n))

/-- Countdown induction for a public-trip-count loop returning to `headPC`:
given a body contract stepping `Inv (k + 1) → Inv k` for every `k < N`,
produces `Contract E headPC headPC (Inv N) (Inv 0)`. -/
theorem contract_loop (E : Env) (headPC : BitVec 64) (Inv : Nat → State → Prop) :
    ∀ N : Nat,
      (∀ k : Nat, k < N → Contract E headPC headPC (Inv (k + 1)) (Inv k)) →
      Contract E headPC headPC (Inv N) (Inv 0)
  | 0, _ => Contract.refl E headPC (Inv 0)
  | N + 1, h =>
    Contract.seq
      (h N (Nat.lt_succ_self N))
      (contract_loop E headPC Inv N fun k hk => h k (Nat.lt_succ_of_lt hk))

/-- Do-while loop with split latch exit (`N + 1` total iterations):
runs `N` back-edge iterations (`headPC → headPC`, stepping `Inv (k + 1) → Inv k`)
followed by the final latch-exit iteration (`headPC → exitPC`, stepping `Inv 0 → ExitPost`). -/
theorem contract_dowhile (E : Env) (headPC exitPC : BitVec 64)
    (Inv : Nat → State → Prop) (ExitPost : State → Prop) (N : Nat)
    (hBack : ∀ k : Nat, k < N → Contract E headPC headPC (Inv (k + 1)) (Inv k))
    (hExit : Contract E headPC exitPC (Inv 0) ExitPost) :
    Contract E headPC exitPC (Inv N) ExitPost :=
  Contract.seq (contract_loop E headPC Inv N hBack) hExit

/-- Guarded skip-or-do-while loop: if `skipCond s` holds, takes the zero-iteration skip
`guardPC → exitPC`; otherwise enters `headPC` and runs `N + 1` do-while iterations to `exitPC`. -/
theorem contract_guarded_loop (E : Env) (guardPC headPC exitPC : BitVec 64)
    (Pre ExitPost : State → Prop) (skipCond : State → Prop)
    (Inv : Nat → State → Prop) (N : Nat)
    (hSkip : Contract E guardPC exitPC (fun s => Pre s ∧ skipCond s) ExitPost)
    (hEnter : Contract E guardPC headPC (fun s => Pre s ∧ ¬ skipCond s) (Inv N))
    (hBack : ∀ k : Nat, k < N → Contract E headPC headPC (Inv (k + 1)) (Inv k))
    (hExit : Contract E headPC exitPC (Inv 0) ExitPost) :
    Contract E guardPC exitPC Pre ExitPost :=
  Contract.branch skipCond hSkip
    (Contract.seq hEnter (contract_dowhile E headPC exitPC Inv ExitPost N hBack hExit))

end CertiFFI.Card.Walk.RegionLoop
end
