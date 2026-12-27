/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.AbiImageFacts
public import IsaWitness.UserView.Interface.Abi

open IsaWitness.Std.UserView.Abi (Preserved SpAligned)
@[expose] public section
/-!
# IsaWitness.Cycle.Interface.CallContract

[F] (runtime premises, D1772(4); phasec docs/runtime-premises.md §2-§3; D1743 placement: Cycle
program machinery). Statements only. The vocabulary of callee contracts, generic over the state
type `St` of the step relation: a card's step (`UserCycle`, over `State`) or OSWitness's own-step
relation (over its own state). Every notion reads a state through a projection `proj : St →
CallView`.

S1.1:
* `CallView`: the ABI `View` plus `tpidr` (TPIDR_EL0). The `View` structure itself is frozen
  (C2f), so the field is added by extension; `(proj t).tpidr`, `.pc`, `.sp` read as in the design.
* `RunS`: `n` consecutive steps of a step relation on any state type (`RunG` is fixed to `State`;
  at `St = State` the two agree, `Release.Export.CallView.runS_iff_runG`).
* `Returned`: the return test (reviewer-3 N1): `pc = ret` with SP back at its entry value.
-/

open IsaWitness.Std.UserView.Abi
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.Cycle.Call
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- The ABI view plus TPIDR_EL0, the thread pointer the Lean runtime finds its heap through
(design §1). A program that never writes TPIDR_EL0 keeps it, so contracts list it with
`Preserved`. -/
structure CallView extends View where
  /-- TPIDR_EL0. -/
  tpidr : BitVec 64

/-- `n` consecutive steps of a step relation on the state type `St`. -/
inductive RunS {St : Type} (step : St → St → Prop) : Nat → St → St → Prop where
  | zero (s : St) : RunS step 0 s s
  | succ {n : Nat} {s u t : St} : step s u → RunS step n u t → RunS step (n + 1) s t

/-- The return test for a call entered at `s` with return address `ret`: `t`'s PC is `ret` and
its SP equals the entry SP (design §2, reviewer-3 N1). A hit of `ret` in a deeper frame has a lower
SP PROVIDED some frame between the entry and that hit allocates stack, which holds for any AAPCS64
frame that saves LR on the stack. The residual case is a frameless chain (LR kept in callee-saved
registers, SP never moved) that re-enters the caller's code at `ret` with an equal SP: there this
test fires before the real return. A client excludes it by its own call graph (no call back into
the caller, vacuous for leaf cards) or by a stack-use condition (reviewer-2). -/
def Returned {St : Type} (proj : St → CallView) (s t : St) (ret : VA) : Prop :=
  (proj t).pc = ret ∧ (proj t).sp = (proj s).sp

/-! ## S1.3: the callee contract

* `CallContract σ`: pre, post (on the call views and a ghost state `σ`), the write footprint, and a
  stack bound.
* `InStackBelow v k`: `[v.sp - k, v.sp)`, the callee's own frame.
* `Footprint C KW v g`: the contract's writes, its stack, and `KW` (bytes a kernel event or the
  environment may change whatever the callee does: rseq kernel fields, [vvar]; supplied by the
  Join from the launch record).
* `ContentFrame content F s t`: outside `F`, every byte's CONTENT is unchanged (burn-3 R5: content
  is the byte a page holds whether or not it is resident, OSWitness `space.content`, not the EL0
  read `View.mem`). `content` is a parameter of the state type.
* `PermsConfined v v' F`: EL0 read and execute permission change only inside `F` (N5).
* `ReturnFacts`: what a contract promises at its first return: the post, `Preserved`, `tpidr`
  kept, the content frame and the permission confinement, all outside the footprint fixed at entry.
-/

/-- A callee contract with ghost state `σ`. A proved card is one with `σ = Unit` (design §2). -/
structure CallContract (σ : Type) where
  /-- Arguments and ghost state at entry. -/
  pre : CallView → σ → Prop
  /-- Results and ghost state at return, given the entry view and ghost state. -/
  post : CallView → σ → CallView → σ → Prop
  /-- The write footprint, fixed at the entry view and ghost state. -/
  writes : CallView → σ → VA → Prop
  /-- Bytes below the entry SP the whole call tree may use. -/
  stack : Nat

/-- `va ∈ [v.sp - k, v.sp)`: the callee's own stack frame. The caller's frame lies at or above
the entry SP, outside it. -/
def InStackBelow (v : CallView) (k : Nat) (va : VA) : Prop :=
  ∃ j, j < k ∧ va = v.sp - BitVec.ofNat 64 (j + 1)

/-- The bytes a call may change: the contract's writes, its stack frame, and `KW`. -/
def Footprint {σ : Type} (C : CallContract σ) (KW : VA → Prop) (v : CallView) (g : σ)
    (va : VA) : Prop :=
  C.writes v g va ∨ InStackBelow v C.stack va ∨ KW va

/-- Outside `F`, the content of every byte is the same in `t` as in `s`. -/
def ContentFrame {St : Type} (content : St → VA → Option (BitVec 8)) (F : VA → Prop)
    (s t : St) : Prop :=
  ∀ va, ¬ F va → content t va = content s va

/-- EL0 read and execute permission change only inside `F` (both grant and revoke are allowed
there, e.g. an allocator mapping or purging its own pages). Known limit (reviewer-2 LOW): only
`readable`/`exec` are constrained, as `CallView` carries no write permission, so a callee that
revokes WRITE permission outside `F` still meets this; the caller's next store then faults (no
silent corruption). A claim that promises no fault after a return needs write permission in the
view. -/
def PermsConfined (v v' : CallView) (F : VA → Prop) : Prop :=
  ∀ va, ¬ F va → v'.readable va = v.readable va ∧ v'.exec va = v.exec va

/-- What contract `C` promises when a call entered at `s` with ghost state `g` returns at `t`. -/
def ReturnFacts {St σ : Type} (proj : St → CallView) (content : St → VA → Option (BitVec 8))
    (KW : VA → Prop) (C : CallContract σ) (s : St) (g : σ) (t : St) : Prop :=
  ∃ g', C.post (proj s) g (proj t) g' ∧ Preserved (proj s).toView (proj t).toView ∧
    (proj t).tpidr = (proj s).tpidr ∧
    ContentFrame content (Footprint C KW (proj s) g) s t ∧
    PermsConfined (proj s) (proj t) (Footprint C KW (proj s) g)

/-! ## S1.6: the caller's step with whole calls

* `RunUntil step stop n s t`: a run of `n` steps from `s` to `t` in which no state strictly after
  `s` and strictly before `t` meets `stop` (the path is explicit; `s` and `t` are not tested).
* `blTarget v`: the target of the `BL` at `v.pc`, read through the view's `mem` (the EL0 data
  read). A code page that is execute-only reads `none` here, so a `BL` on it is not recognised and
  the caller's ordinary step facts must cover it (no unsoundness, only no call rule).
* `CallEnd`: where a whole call stops: the first return to `pc + 4` with the SP at the `BL`, or a
  terminal state.
* `StepWithCalls step proj Terminal calls`: an ordinary step at a state that is not at a `BL` to a
  contracted target, or a whole call: the `BL` step, then a run of `step` to its first `CallEnd`.
  Defined by RUN SHAPE only (reviewer-3 L4): no contract's post is in it; callRule supplies posts.
  `Terminal` is a parameter until S1.2 lands its OSWitness definition.
-/

/-- A run of `n` steps from `s` to `t` in which no state strictly between them meets `stop`. -/
inductive RunUntil {St : Type} (step : St → St → Prop) (stop : St → Prop) :
    Nat → St → St → Prop where
  | zero (s : St) : RunUntil step stop 0 s s
  | succ {n : Nat} {s u t : St} : step s u → (n ≠ 0 → ¬ stop u) → RunUntil step stop n u t →
      RunUntil step stop (n + 1) s t

/-- The target of the `BL` instruction at `v.pc` (encoding `100101 imm26`, target
`pc + SignExtend(imm26:00)`), when the four bytes at `v.pc` read and are a `BL`. -/
def blTarget (v : CallView) : Option VA :=
  match readLE v.toView v.pc 4 with
  | some n =>
    let w : BitVec 32 := BitVec.ofNat 32 n
    if w.extractLsb' 26 6 = 0b100101#6 then
      some (v.pc + ((w.extractLsb' 0 26 ++ (0#2 : BitVec 2)).signExtend 64))
    else none
  | none => none

/-- `s` is at a `BL` whose target is contracted in `calls`. -/
def AtContractedBl {St : Type} (proj : St → CallView)
    (calls : List (VA × Σ σ : Type, CallContract σ)) (s : St) : Prop :=
  ∃ tgt c, blTarget (proj s) = some tgt ∧ (tgt, c) ∈ calls

/-- Where a whole call started by the `BL` at `s` stops: back at `pc + 4` with the SP of `s`
(`Returned`, with the `BL` state as the entry: a `BL` leaves SP unchanged), or terminal. -/
def CallEnd {St : Type} (proj : St → CallView) (Terminal : St → Prop) (s t : St) : Prop :=
  Returned proj s t ((proj s).pc + 4) ∨ Terminal t

/-- The caller's step: an ordinary step not at a contracted `BL`, or a whole call: the `BL` step
to `u`, then either `u` already ends the call (`t = u`), or `u` does not and a run of `step` goes
on to the first `CallEnd` (`RunUntil` never tests its own start, so `¬ CallEnd u` is stated:
reviewer-2 LOW, the end reached is the FIRST one). -/
def StepWithCalls {St : Type} (step : St → St → Prop) (proj : St → CallView)
    (Terminal : St → Prop) (calls : List (VA × Σ σ : Type, CallContract σ)) (s t : St) : Prop :=
  (¬ AtContractedBl proj calls s ∧ step s t) ∨
  (AtContractedBl proj calls s ∧ ∃ u, step s u ∧
    ((CallEnd proj Terminal s u ∧ t = u) ∨
     (¬ CallEnd proj Terminal s u ∧ ∃ m, RunUntil step (CallEnd proj Terminal s) m u t ∧
        CallEnd proj Terminal s t)))

/-! ## S1.4: safety of a callee contract

`SatisfiesSafe` is UNIVERSAL (burn-3 R1): from every entry state that meets the contract's pre,
with SP 16-byte aligned and the stack reservation `Resv` covering `C.stack` bytes below SP, EVERY
run of `step` that has met no return and no terminal state strictly before its last state either
ends terminal, or has not returned, or meets `ReturnFacts` at that first return. `Terminal`
(exit_group, seccomp kill, external kill; NOT a fault of the callee's own instruction: reviewer-3
MED) is a parameter until S1.2 lands it; `Resv` is the launch record's stack reservation. -/

/-- A call entered at `s` with return address `ret` stops at its first return or a terminal
state. -/
def CallStop {St : Type} (proj : St → CallView) (Terminal : St → Prop) (s : St) (ret : VA)
    (t : St) : Prop :=
  Returned proj s t ret ∨ Terminal t

/-- The entry conditions of a call to `entry` under contract `C` with ghost state `g`. -/
def CallEntry {St σ : Type} (proj : St → CallView) (Resv : CallView → Nat → Prop) (entry : VA)
    (C : CallContract σ) (s : St) (ret : VA) (g : σ) : Prop :=
  (proj s).pc = entry ∧ (proj s).gpr 30 = ret ∧ SpAligned (proj s).toView ∧
    Resv (proj s) C.stack ∧ C.pre (proj s) g

/-- **SAFETY** of contract `C` for the code at `entry`, over the step relation `step`: partial
correctness at the FIRST return.

REQUIREMENT on `Terminal` (reviewer-2 MED, for S1.2): runs are cut at a terminal state too, which
is sound only if `Terminal` is ABSORBING: truly final (process exit, fatal signal, the run's end),
with `Terminal t → ¬ step t u` proved. A `Terminal` that includes a state the thread continues
from (kernel entry, a blocked state, a signal-handler entry) would let a callee that makes a
syscall or takes a signal owe nothing at its real return. If S1.2 cannot make `Terminal`
absorbing, `CallStop` must become `Returned` only. -/
def SatisfiesSafe {St σ : Type} (step : St → St → Prop) (proj : St → CallView)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Resv : CallView → Nat → Prop)
    (Terminal : St → Prop) (entry : VA) (C : CallContract σ) : Prop :=
  ∀ s ret g, CallEntry proj Resv entry C s ret g →
    ∀ n t, RunUntil step (CallStop proj Terminal s ret) n s t →
      Terminal t ∨ ¬ Returned proj s t ret ∨ ReturnFacts proj content KW C s g t

/-! ## S1.5: liveness of a callee contract

`SatisfiesLive` is a separate clause (reviewer-3 R-D). `own ⊆ step`, and one rank on states such
that, at every state reached from a contract entry before its first return or terminal state:
an OWN successor exists; every own step stops the call (returns or ends) or lowers the rank; every
other step (an environment step) does not raise it. So every run returns or ends within finitely
many own steps, and callRule's progress half has an own step to take. -/

/-- `u` is reached from the call entry `s` (return address `ret`) by a run that has met no stop,
and `u` itself is not a stop. -/
def ReachedBefore {St : Type} (step : St → St → Prop) (proj : St → CallView)
    (Terminal : St → Prop) (s : St) (ret : VA) (u : St) : Prop :=
  ∃ n, RunUntil step (CallStop proj Terminal s ret) n s u ∧ ¬ CallStop proj Terminal s ret u

/-- **LIVENESS** of contract `C` for the code at `entry`: own steps (`own ⊆ step`) make
progress under a rank that environment steps do not raise. -/
def SatisfiesLive {St σ : Type} (step own : St → St → Prop) (proj : St → CallView)
    (Resv : CallView → Nat → Prop) (Terminal : St → Prop) (entry : VA) (C : CallContract σ) :
    Prop :=
  (∀ u u', own u u' → step u u') ∧
  ∃ rank : St → Nat, ∀ s ret g u, CallEntry proj Resv entry C s ret g →
    ReachedBefore step proj Terminal s ret u →
      (∃ u', own u u') ∧
      (∀ u', own u u' → CallStop proj Terminal s ret u' ∨ rank u' < rank u) ∧
      (∀ u', step u u' → ¬ own u u' → rank u' ≤ rank u)

/-- A contract holds for the code at `entry`: safety and liveness (design §2).

What it promises (reviewer-2 MED): every run RETURNS WITH THE POST OR ENDS TERMINAL. `CallStop`
includes `Terminal` in both clauses, so `Satisfies` never promises a return: a callee every step
of which ends the process satisfies every contract
(`Release.Export.CallView.satisfies_of_stepTerminal`).
That is sound for a no-corruption claim; a caller claim "the call returns with the post" is
conditional on the process not ending. Design §2 narrows `Terminal` (S1.2) to exit_group, seccomp
kill and external kill, EXCLUDING a fault of the callee's own instruction, so a crashing callee
does NOT satisfy a contract this way. Making `Satisfies` promise a return would need `Terminal` to
exclude every fatal outcome: a spec decision. -/
def Satisfies {St σ : Type} (step own : St → St → Prop) (proj : St → CallView)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Resv : CallView → Nat → Prop)
    (Terminal : St → Prop) (entry : VA) (C : CallContract σ) : Prop :=
  SatisfiesSafe step proj content KW Resv Terminal entry C ∧
    SatisfiesLive step own proj Resv Terminal entry C

end CertiFFI.Card.Rules.Std.Cycle.Call
