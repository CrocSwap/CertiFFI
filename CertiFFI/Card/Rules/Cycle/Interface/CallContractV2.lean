/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.AbiImageFacts
public import CertiFFI.Card.Rules.Cycle.Interface.CallContract

open IsaWitness.Std.UserView.Abi (Preserved SpAligned)
@[expose] public section
/-!
# IsaWitness.Cycle.Interface.CallContractV2

[F] Callee contracts, version 2 (lane CC, reviewer-3 REVISE R2/R3 on the S2 review). Statements
only. `CallContract` (v1) is frozen, so the changes are a new version beside it:

* **R3, write permission.** `CallViewW` extends v1's `CallView` with `writable` (EL0 write
  permission). A card that STORES into memory a callee returned (example segment 2 into the new
  object) needs "the bytes are EL0-writable" from the callee's post, and `PermsConfinedW` constrains
  write permission too (closes reviewer-2's LOW on v1 `PermsConfined`).
* **R2, the call step is the step that EXECUTES the `BL`.** At a `BL` state an OS-level step may
  also be an interrupt that resumes the same state (a stutter). v1 `StepWithCalls` took any step
  from a contracted `BL` as the call. Here `BlStepW s u` holds when `u`'s PC is the `BL`'s target;
  every other step from `s` is an ordinary macro step. `CallEntry` is then owed only for
  BL-executing steps.

* **Partial correctness (Doug, reviewer-3 R5 option (iv)).** A v2 contract is SAFETY only: if the
  call returns, the post, `Preserved`, `tpidr`, the frame and the permission confinement hold.
  v1's liveness half (`SatisfiesLive`) has no v2 counterpart: at an OS-level step relation an
  interrupt that resumes the same state is a step no rank can decrease. Termination is a later
  whole-program layer with one fairness premise, not a per-contract obligation.

Everything else keeps v1's shape and reuses v1 where it is view-agnostic (`RunS`, `RunUntil`,
`InStackBelow`, `ContentFrame`, `blTarget`).
-/

open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call.CallView
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.Cycle.Call
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- The call view with EL0 write permission. -/
structure CallViewW extends CallView where
  /-- `va`'s page maps with EL0 write permission. -/
  writable : VA → Bool

/-- A callee contract over `CallViewW` with ghost state `σ`. -/
structure CallContractW (σ : Type) where
  pre : CallViewW → σ → Prop
  post : CallViewW → σ → CallViewW → σ → Prop
  writes : CallViewW → σ → VA → Prop
  stack : Nat

/-- The bytes a call may change: the contract's writes, its stack frame, and `KW`. -/
def FootprintW {σ : Type} (C : CallContractW σ) (KW : VA → Prop) (v : CallViewW) (g : σ)
    (va : VA) : Prop :=
  C.writes v g va ∨ InStackBelow v.toCallView C.stack va ∨ KW va

/-- EL0 read, write and execute permission change only inside `F`. -/
def PermsConfinedW (v v' : CallViewW) (F : VA → Prop) : Prop :=
  ∀ va, ¬ F va →
    v'.readable va = v.readable va ∧ v'.exec va = v.exec va ∧ v'.writable va = v.writable va

/-- `t`'s PC is `ret` and its SP is the entry's. -/
def ReturnedW {St : Type} (proj : St → CallViewW) (s t : St) (ret : VA) : Prop :=
  (proj t).pc = ret ∧ (proj t).sp = (proj s).sp

/-- What contract `C` promises when a call entered at `s` with ghost state `g` returns at `t`. -/
def ReturnFactsW {St σ : Type} (proj : St → CallViewW) (content : St → VA → Option (BitVec 8))
    (KW : VA → Prop) (C : CallContractW σ) (s : St) (g : σ) (t : St) : Prop :=
  ∃ g', C.post (proj s) g (proj t) g' ∧ Preserved (proj s).toView (proj t).toView ∧
    (proj t).tpidr = (proj s).tpidr ∧
    ContentFrame content (FootprintW C KW (proj s) g) s t ∧
    PermsConfinedW (proj s) (proj t) (FootprintW C KW (proj s) g)

/-- The step `s → u` EXECUTES a `BL` at `s` to a contracted target: `u`'s PC is the target. -/
def BlStepW {St : Type} (proj : St → CallViewW)
    (calls : List (VA × Σ σ : Type, CallContractW σ)) (s u : St) : Prop :=
  ∃ tgt c, blTarget (proj s).toCallView = some tgt ∧ (tgt, c) ∈ calls ∧ (proj u).pc = tgt

/-- Where a whole call started at `s` stops: back at `pc + 4` with `s`'s SP, or terminal. -/
def CallEndW {St : Type} (proj : St → CallViewW) (Terminal : St → Prop) (s t : St) : Prop :=
  ReturnedW proj s t ((proj s).pc + 4) ∨ Terminal t

/-- The caller's step: an ordinary step that does not execute a contracted `BL`, or a whole call:
the BL-executing step to `u`, then (unless `u` already ends the call) a run to the first
`CallEndW`. Defined by run shape only. -/
def StepWithCallsW {St : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (Terminal : St → Prop) (calls : List (VA × Σ σ : Type, CallContractW σ)) (s t : St) : Prop :=
  (step s t ∧ ¬ BlStepW proj calls s t) ∨
  (∃ u, step s u ∧ BlStepW proj calls s u ∧
    ((CallEndW proj Terminal s u ∧ t = u) ∨
     (¬ CallEndW proj Terminal s u ∧ ∃ m, RunUntil step (CallEndW proj Terminal s) m u t ∧
        CallEndW proj Terminal s t)))

/-- A call entered at `s` with return address `ret` stops at its first return or a terminal
state. -/
def CallStopW {St : Type} (proj : St → CallViewW) (Terminal : St → Prop) (s : St) (ret : VA)
    (t : St) : Prop :=
  ReturnedW proj s t ret ∨ Terminal t

/-- The entry conditions of a call to `entry` under `C` with ghost state `g`. -/
def CallEntryW {St σ : Type} (proj : St → CallViewW) (Resv : CallViewW → Nat → Prop)
    (entry : VA) (C : CallContractW σ) (s : St) (ret : VA) (g : σ) : Prop :=
  (proj s).pc = entry ∧ (proj s).gpr 30 = ret ∧ SpAligned (proj s).toView ∧
    Resv (proj s) C.stack ∧ C.pre (proj s) g

/-- A v2 contract holds for the code at `entry` (v1 `SatisfiesSafe` over `CallViewW`): every run
from an entry that reaches its first return gives the `ReturnFactsW`. `Terminal` must be
absorbing. -/
def SatisfiesSafeW {St σ : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Resv : CallViewW → Nat → Prop)
    (Terminal : St → Prop) (entry : VA) (C : CallContractW σ) : Prop :=
  ∀ s ret g, CallEntryW proj Resv entry C s ret g →
    ∀ n t, RunUntil step (CallStopW proj Terminal s ret) n s t →
      Terminal t ∨ ¬ ReturnedW proj s t ret ∨ ReturnFactsW proj content KW C s g t

/-- `u` is reached from the call entry `s` by a run that met no stop, and is not a stop. -/
def ReachedBeforeW {St : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (Terminal : St → Prop) (s : St) (ret : VA) (u : St) : Prop :=
  ∃ n, RunUntil step (CallStopW proj Terminal s ret) n s u ∧ ¬ CallStopW proj Terminal s ret u

end CertiFFI.Card.Rules.Std.Cycle.Call
