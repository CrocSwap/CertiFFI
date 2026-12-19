/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.Relation

/-!
# CT0 Architectural Constant-Time Interface (D1634, Deliverable 1, [F])

Chip-agnostic multi-step architectural constant-time statement: low-equivalent
initial states under `inv` produce identical per-cycle observation traces
(PC, fetch/walk/load/store addresses & sizes, faults/exceptions, barriers,
cache ops — write payloads erased).
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace CertiFFI.Grades
set_option autoImplicit false

/-- **CT0 (Architectural Constant-Time)**:
    Every `n`-step run from `inv`-valid, `LowEq π` states produces identical
    `TraceObs` (PC and payload-erased architectural event deltas). -/
def CT0 (step : StepRel) (π : SecPolicy) (inv : State → Prop) : Prop :=
  ∀ (n : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunN step n s₁ t₁ obs₁ → RunN step n s₂ t₂ obs₂ →
    obs₁ = obs₂


/-! ## D1 Fix Addition: Full-Run CT0 with Equal Length, Final PC & Well-Formed Policy

`CT0` above is the bounded-step fragment retained for additive C2f compatibility
only; `CT0Full` below is the canonical architectural constant-time contract
closing Reviewer-2 HIGH-1 (equal length to return + halting/progress
equivalence), HIGH-2 (constrained to `SecPolicy.ofLocs`), and LOW-3 (final PC
observed).
-/

/-- **CT0Full (Canonical Architectural Constant-Time)**:
    Under well-formed policy `SecPolicy.ofLocs pub pubMem`, invariant `inv`,
    and return/halt predicate `halt`:
    1. Any two full runs (`RunToHalt`) from low-equivalent valid states have
       equal step count (`n₁ = n₂`), identical `TraceObs`, and equal final PC.
    2. Halting equivalence: one valid low-equivalent state has a halting run
       iff the other does.
    3. Prefix step-progress equivalence: after any `n` steps from valid
       low-equivalent states, one can take another step iff the other can. -/
def CT0Full (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halt : State → Prop) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  (∀ (n₁ n₂ : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step halt n₁ s₁ t₁ obs₁ →
    RunToHalt step halt n₂ s₂ t₂ obs₂ →
    n₁ = n₂ ∧ obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC) ∧
  (∀ (s₁ s₂ : State),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    ((∃ n₁ t₁ obs₁, RunToHalt step halt n₁ s₁ t₁ obs₁) ↔
     (∃ n₂ t₂ obs₂, RunToHalt step halt n₂ s₂ t₂ obs₂))) ∧
  (∀ (n : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunN step n s₁ t₁ obs₁ → RunN step n s₂ t₂ obs₂ →
    ((∃ u₁, step t₁ u₁) ↔ (∃ u₂, step t₂ u₂)))


/-! ## HIGH-3 / MED-3 Fix Addition: Canonical `CT0ToReturn` (Fixed Return Halt)

**Grade status (MED-3)**: `CT0` (bounded-step) and `CT0Full` (free-`halt`
parameter) above are DEPRECATED D1 fragments retained solely for C2f additive
compatibility. ONLY `CT0ToReturn` below (with `TwoRunStepFullP` in
`Interface/Relation.lean`) counts for a security grade.

**Canonical observer (LOW-3)**: `gradeCycleObs` (write payload erased; MTE
allocation tag conservatively kept observable) is the canonical architectural
observer; `gradeEraseFull` and `GradeTimingRec` are tag-erasing projections.
-/

/-- Fixed architectural return predicate: execution halts at public return
    address `retPC` (never a caller-chosen `True`/`False` predicate). -/
def ReturnTo (retPC : BitVec 64) (s : State) : Prop :=
  s.regs._PC = retPC

/-- **CT0ToReturn (Canonical Architectural Constant-Time, HIGH-3 closed)**:
    Under well-formed policy `SecPolicy.ofLocs pub pubMem`, invariant `inv`,
    and concrete public return address `retPC`:
    1. Any two full runs to `ReturnTo retPC` from valid low-equivalent states
       have equal length (`n₁ = n₂`), identical `TraceObs`, and equal final PC.
    2. Halting equivalence to `ReturnTo retPC`.
    3. Non-vacuous prefix trace, PC, and step-progress equivalence along EVERY
       `n`-step `RunN` prefix (so even an unreachable `retPC` cannot make a
       leaky or stuck machine pass `CT0ToReturn`). -/
def CT0ToReturn (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  (∀ (n₁ n₂ : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
    n₁ = n₂ ∧ obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC) ∧
  (∀ (s₁ s₂ : State),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    ((∃ n₁ t₁ obs₁, RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁) ↔
     (∃ n₂ t₂ obs₂, RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂))) ∧
  (∀ (n : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunN step n s₁ t₁ obs₁ → RunN step n s₂ t₂ obs₂ →
    obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC ∧
    ((∃ u₁, step t₁ u₁) ↔ (∃ u₂, step t₂ u₂)))


/-! ## MED-1 Fix Addition: `RunNBeforeHalt` & `CT0Return` (Stops at Return)

Restricts prefix checks to states that have NOT yet reached `ReturnTo retPC`,
so caller code executed after return is never included, while requiring entry
to start before return (`∀ s, inv s → ¬ ReturnTo retPC s`) so trivial/already-
halted starts cannot make a leaky machine vacuous.
-/

/-- Bounded `n`-step prefix that has not yet passed `halt`. -/
inductive RunNBeforeHalt (step : StepRel) (halt : State → Prop) :
    Nat → State → State → TraceObs → Prop where
  | zero (s : State) : RunNBeforeHalt step halt 0 s s []
  | succ {n : Nat} {s m t : State} {obs : TraceObs} :
      ¬ halt s → step s m → RunNBeforeHalt step halt n m t obs →
      RunNBeforeHalt step halt (n + 1) s t (gradeCycleObs s m :: obs)

/-- **CT0Return (Canonical Architectural Constant-Time, MED-1 + HIGH-3 closed)**:
    1. Every valid initial state starts before return (`¬ ReturnTo retPC s`).
    2. Full runs to `ReturnTo retPC` have equal length, identical `TraceObs`,
       and equal final PC.
    3. Halting equivalence to `ReturnTo retPC`.
    4. Non-vacuous prefix trace, PC, and step-progress equivalence on every
       `RunNBeforeHalt step (ReturnTo retPC)` prefix (stops at return; never
       quantifies over caller code after `retPC`). -/
def CT0Return (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  (∀ s : State, inv s → ¬ ReturnTo retPC s) ∧
  (∀ (n₁ n₂ : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂ →
    n₁ = n₂ ∧ obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC) ∧
  (∀ (s₁ s₂ : State),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    ((∃ n₁ t₁ obs₁, RunToHalt step (ReturnTo retPC) n₁ s₁ t₁ obs₁) ↔
     (∃ n₂ t₂ obs₂, RunToHalt step (ReturnTo retPC) n₂ s₂ t₂ obs₂))) ∧
  (∀ (n : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunNBeforeHalt step (ReturnTo retPC) n s₁ t₁ obs₁ →
    RunNBeforeHalt step (ReturnTo retPC) n s₂ t₂ obs₂ →
    obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC ∧
    ((∃ u₁, step t₁ u₁) ↔ (∃ u₂, step t₂ u₂)))


/-! ## HIGH-E Addition: Non-Vacuous Canonical `CT0G` (`InvAdmissible` Required) -/

/-- **Canonical CT0G (HIGH-E + MED-1 + MED-6 closed)**:
    `CT0Return` strengthened with `InvAdmissible (SecPolicy.ofLocs pub pubMem) inv`,
    ruling out `inv := False`, singleton-secret invariants, and empty secret
    sets (`pubMem := True`). -/
def CT0G (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) : Prop :=
  InvAdmissible (SecPolicy.ofLocs pub pubMem) inv ∧
  CT0Return step pub pubMem inv retPC


/-! ## MED-13 Addition: `CT0V2` (Uses `InvAdmissibleV2`) -/

/-- **Canonical CT0V2**: `InvAdmissibleV2` (memory OR register secrets) plus
    `CT0Return` (stops at return, non-vacuous entry before return). -/
def CT0V2 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) : Prop :=
  InvAdmissibleV2 pub pubMem inv ∧
  CT0Return step pub pubMem inv retPC


/-! ## HIGH-N (V3) Addition: Canonical `CT0V3` (ABI `ReturnFrom`, NO `retPC`) -/

/-- **Canonical CT0V3 (HIGH-N + HIGH-E + MED-1/13 closed)**:
    No `retPC` parameter! Full runs stop ONLY at `ReturnFrom s` (`PC = entry x30
    ∧ SP_EL0 = entry SP_EL0`):
    1. `InvAdmissibleV3 pub pubMem inv` (`x30, SP_EL0 ∈ pub`, entry ≠ LR,
       distinct-secret pair, `LowEq`-closed).
    2. Non-vacuous liveness: at least one `inv`-valid state has a full return
       run (`RunToHalt step (ReturnFrom s)`), ruling out `step := False`.
    3. Full runs from low-equivalent entries have equal length, identical
       `TraceObs`, and equal final PC.
    4. Halting equivalence to `ReturnFrom`.
    5. Prefix trace, PC, and step-progress equivalence on every
       `RunNBeforeHalt step (ReturnFrom s)` prefix (stops at return). -/
def CT0V3 (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  InvAdmissibleV3 pub pubMem inv ∧
  (∃ n s t obs, inv s ∧ RunToHalt step (ReturnFrom s) n s t obs) ∧
  (∀ (n₁ n₂ : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToHalt step (ReturnFrom s₁) n₁ s₁ t₁ obs₁ →
    RunToHalt step (ReturnFrom s₂) n₂ s₂ t₂ obs₂ →
    n₁ = n₂ ∧ obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC) ∧
  (∀ (s₁ s₂ : State),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    ((∃ n₁ t₁ obs₁, RunToHalt step (ReturnFrom s₁) n₁ s₁ t₁ obs₁) ↔
     (∃ n₂ t₂ obs₂, RunToHalt step (ReturnFrom s₂) n₂ s₂ t₂ obs₂))) ∧
  (∀ (n : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunNBeforeHalt step (ReturnFrom s₁) n s₁ t₁ obs₁ →
    RunNBeforeHalt step (ReturnFrom s₂) n s₂ t₂ obs₂ →
    obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC ∧
    ((∃ u₁, step t₁ u₁) ↔ (∃ u₂, step t₂ u₂)))


/-! ## HIGH-P (V4) Addition: Canonical `CT0V4` (`RunToReturn` + `x30 ∉ img`) -/

/-- **Canonical CT0V4 (HIGH-P + HIGH-N + HIGH-E + MED-1/13 closed)**:
    Binds `img` to `s.mem` & fetches, requires `x30 ∉ img` (`InvAdmissibleV4`),
    and requires every full return run (`RunToReturn`) to exit via an actual
    `RET*`/`ERET*` instruction to `ReturnFrom s`.
    At claim instantiation (MED-S), `step` is fixed to the Sail architectural
    cycle relation (`IsaWitness.Release.*`). -/
def CT0V4 (img : List (BitVec 64 × BitVec 32)) (step : StepRel)
    (pub : List Loc) (pubMem : Nat → Prop) (inv : State → Prop) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  InvAdmissibleV4 img pub pubMem inv ∧
  (∀ p ∈ img,
    pubMem p.1.toNat ∧ pubMem (p.1.toNat + 1) ∧
    pubMem (p.1.toNat + 2) ∧ pubMem (p.1.toNat + 3) ∧
    ∀ s : State, inv s → readWord32 s.mem p.1.toNat = some p.2) ∧
  (∃ n s t obs, inv s ∧ RunToReturn step img s n s t obs) ∧
  (∀ (n₁ n₂ : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunToReturn step img s₁ n₁ s₁ t₁ obs₁ →
    RunToReturn step img s₂ n₂ s₂ t₂ obs₂ →
    n₁ = n₂ ∧ obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC) ∧
  (∀ (s₁ s₂ : State),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    ((∃ n₁ t₁ obs₁, RunToReturn step img s₁ n₁ s₁ t₁ obs₁) ↔
     (∃ n₂ t₂ obs₂, RunToReturn step img s₂ n₂ s₂ t₂ obs₂))) ∧
  (∀ (n : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
    inv s₁ → inv s₂ → LowEq π s₁ s₂ →
    RunNBeforeHalt step (ReturnFrom s₁) n s₁ t₁ obs₁ →
    RunNBeforeHalt step (ReturnFrom s₂) n s₂ t₂ obs₂ →
    obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC ∧
    ((∃ u₁, step t₁ u₁) ↔ (∃ u₂, step t₂ u₂)))


/-! ## HIGH-Q (V5) Addition: Canonical `CT0V5` (`∀-liveness` to `RunToReturn`) -/

/-- **Canonical CT0V5 (HIGH-Q closed, refutes PlantGr9 P25)**:
    Strengthens `CT0V4` with **`∀-liveness`**: EVERY `inv`-valid entry state
    must have a genuine `RunToReturn` (exiting via a `RET*`/`ERET*` instruction
    in `img` to `ReturnFrom s`), ruling out `inv` admitting non-RET fake-return
    entries (PlantGr9 P25). -/
def CT0V5 (img : List (BitVec 64 × BitVec 32)) (step : StepRel)
    (pub : List Loc) (pubMem : Nat → Prop) (inv : State → Prop) : Prop :=
  CT0V4 img step pub pubMem inv ∧
  (∀ s : State, inv s → ∃ n t obs, RunToReturn step img s n s t obs)


/-! ## MED-V1 Addition: Deterministic `CT0V5Det` -/

/-- Deterministic `CT0V5`: rules out nondeterministic fake-return branches
    even when `step` is not yet specialized to `modelCycleStep real`. -/
def CT0V5Det (img : List (BitVec 64 × BitVec 32)) (step : StepRel)
    (pub : List Loc) (pubMem : Nat → Prop) (inv : State → Prop) : Prop :=
  StepDet step ∧ CT0V5 img step pub pubMem inv

end CertiFFI.Grades
