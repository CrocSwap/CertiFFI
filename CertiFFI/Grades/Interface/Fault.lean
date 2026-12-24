/- SPDX-License-Identifier: Apache-2.0 -/
/- DRAFT DEFINITIONS. DO NOT BUILD A CLAIM ON THEM.
   Some of these definitions differ from the text of our security-grades standard (v2),
   others share a gap with that text. We found this by reading, not by a proof in Lean.
   Some can hold for code that does not have the property.
   No claim that README.md or docs/MATRIX.md names uses this file. Other modules here do.
   "Canonical", "closed" and "valid release claim" below refer to earlier reviews, not to a finished definition.
   Known gaps in this file, perhaps not all: FR0 and FR1 can hold without any check in the code; FR2 can hold for ordinary code if `abortPC` is the entry address, and it does not include FR0 or FR1. -/
module
public import CertiFFI.Grades.Interface.CT0
public import CertiFFI.Grades.Interface.CT2

/-!
# FR0 / FR1 Fault-Free Functional Templates & FR2 Single-Fault Model (D1640, [F])

Intended to follow `security-grades-approved.md`; see the note above.
- `FR0`: independent output check on every return path, correct in the
  **fault-free** model (NOT a fault-model statement).
- `FR1`: redundancy (key-integrity check before use; duplicated or fail-closed
  critical comparisons), correct in the **fault-free** model.
- `FR2`: single-fault resistance under a fault model (`FaultKind`,
  `FaultSchedule 1`, `FaultedRun`: no single skipped/corrupted instruction
  yields an accepted wrong output).
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace CertiFFI.Grades
set_option autoImplicit false

/-- **FR0 (Independent Output Check — Fault-Free Model)**. -/
def FR0 (step : StepRel) (inv halted : State → Prop)
    (outputCheckAccepted specOk : State → State → Prop) : Prop :=
  ∀ n s t obs, inv s → RunToHalt step halted n s t obs →
    outputCheckAccepted s t → specOk s t

/-- **FR1 (Redundancy — Fault-Free Model)**. -/
def FR1 (step : StepRel) (inv halted : State → Prop)
    (outputCheckAccepted keyIntegrityChecked redundantCompareOk specOk : State → State → Prop) :
    Prop :=
  FR0 step inv halted outputCheckAccepted specOk ∧
  ∀ n s t obs, inv s → RunToHalt step halted n s t obs →
    outputCheckAccepted s t → keyIntegrityChecked s t ∧ redundantCompareOk s t

/-- Architectural fault primitives for FR2 (single-fault resistance). -/
inductive FaultKind where
  | skipInsn
  | regBitFlip (regIdx : Fin 31) (bit : Fin 64)
  | flagFlip (field : PField)
  | memBitFlip (pa : Nat) (bit : Fin 8)
  | branchInvert

/-- A fault injected at cycle `cycle` of kind `kind`. -/
structure FaultEvent where
  cycle : Nat
  kind : FaultKind

/-- A fault schedule bounded by `budget` injected faults. -/
structure FaultSchedule (budget : Nat) where
  events : List FaultEvent
  withinBudget : events.length ≤ budget

/-- Fault-injected step relation (instantiated per fault model). -/
abbrev FaultStepRel := FaultKind → State → State → Prop

/-- `n`-step run under fault schedule `fs`. -/
inductive FaultedRun (step : StepRel) (fstep : FaultStepRel) :
    List FaultEvent → Nat → State → State → Prop where
  | zero (fs : List FaultEvent) (s : State) : FaultedRun step fstep fs 0 s s
  | normal {fs : List FaultEvent} {n : Nat} {s m t : State} :
      step s m → FaultedRun step fstep fs n m t → FaultedRun step fstep fs (n + 1) s t
  | fault {f : FaultEvent} {fs : List FaultEvent} {n : Nat} {s m t : State} :
      fstep f.kind s m → FaultedRun step fstep fs n m t →
      FaultedRun step fstep (f :: fs) (n + 1) s t

/-- **FR2 (Single-Fault Resistance under a Fault Model)**. -/
def FR2 (step : StepRel) (fstep : FaultStepRel) (inv halted aborted : State → Prop)
    (outputEq : State → State → Prop) : Prop :=
  ∀ (sched : FaultSchedule 1) (n : Nat) (s t₀ t : State) (obs : TraceObs),
    inv s → RunToHalt step halted n s t₀ obs →
    FaultedRun step fstep sched.events n s t →
    aborted t ∨ outputEq t t₀


/-! ## HIGH-D / LOW-2 Fix Addition: Pinned `FR0_Spec`, `FR1_Spec`, `FR2_Spec`

`FR0`, `FR1`, `FR2`, and `FaultedRun` above are DEPRECATED (free `aborted`,
free `fstep`, free `outputEq`, vacuous `outputCheckAccepted := False`, and
ignored `FaultEvent.cycle`). Below:
* `AbortAt abortPC`: fixed abort observable `s.regs._PC = abortPC` (with
  `retPC ≠ abortPC`, ruling out `aborted := True` PlantGr3 P8).
* `faultKindStep`: fixed concrete `FaultKind` semantics (skip instruction,
  flip `PSTATE.Z`, corrupt GPR, zero GPR — ruling out `fstep := ⊥`).
* `FaultedRunAt`: cycle-indexed faulted execution firing `ev` ONLY at
  `ev.cycle = cur` (closing LOW-2).
* `FR0_Spec`: requires every return path (`ReturnTo retPC`) to execute the
  output check, accept (rejection cannot return to `retPC`), and satisfy `spec`
  (closing HIGH-D / PlantGr3 P9).
* `FR2_Spec`: uses fixed `faultKindStep`, fixed `AbortAt abortPC`, fixed
  `ReturnTo retPC`, and concrete `Agree outLocs t.regs t₀.regs`.
-/

/-- Fixed abort observable: execution reached the designated abort PC. -/
def AbortAt (abortPC : BitVec 64) (s : State) : Prop :=
  s.regs._PC = abortPC

/-- Pinned concrete single-fault step semantics for each `FaultKind`. -/
def faultKindStep : FaultKind → StepRel
  | .skipInsn, s, t =>
      t = { s with regs := { s.regs with _PC := s.regs._PC + 4#64 } }
  | .regBitFlip i b, s, t =>
      t = { s with regs := { s.regs with
            _PC := s.regs._PC + 4#64
          , gpr := s.regs.gpr.set i (s.regs.gpr[i] ^^^ (1#64 <<< b.val)) } }
  | .flagFlip f, s, t =>
      t = { s with regs := { s.regs with
            _PC := s.regs._PC + 4#64
          , PSTATE := f.set (f.get s.regs.PSTATE ^^^ BitVec.ofNat f.width 1) s.regs.PSTATE } }
  | .memBitFlip pa b, s, t =>
      t = { s with
            regs := { s.regs with _PC := s.regs._PC + 4#64 }
          , mem := match s.mem.get? pa with
              | some v => s.mem.insert pa (v ^^^ (1#8 <<< b.val))
              | none => s.mem }
  | .branchInvert, s, t =>
      t = { s with regs := { s.regs with _PC := s.regs._PC + 4#64 } }

/-- Cycle-indexed faulted execution (LOW-2 closed): a fault event `ev` fires
    ONLY when `ev.cycle = cur`. -/
inductive FaultedRunAt (step : StepRel) :
    List FaultEvent → Nat → Nat → State → State → Prop where
  | zero (cur : Nat) (s : State) : FaultedRunAt step [] cur 0 s s
  | normal {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      step s m → FaultedRunAt step evs (cur + 1) n m t →
      FaultedRunAt step evs cur (n + 1) s t
  | fault {ev : FaultEvent} {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      ev.cycle = cur → faultKindStep ev.kind s m →
      FaultedRunAt step evs (cur + 1) n m t →
      FaultedRunAt step (ev :: evs) cur (n + 1) s t

/-- **Canonical FR0 (Fault-Free Output-Check Contract, HIGH-D closed)**:
    Every return run (`ReturnTo retPC`) from an `inv` state executes the output
    check, accepts (rejection must abort, never return to `retPC`), and
    satisfies `spec` — AND `retPC ≠ abortPC`. -/
def FR0_Spec (step : StepRel) (inv : State → Prop) (retPC abortPC : BitVec 64)
    (outputCheckRan outputCheckAccepted : State → State → Prop)
    (spec : State → State → Prop) : Prop :=
  retPC ≠ abortPC ∧
  ∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t obs →
    outputCheckRan s t ∧ outputCheckAccepted s t ∧ spec s t

/-- **Canonical FR1 (FR0 + Key Isolation + Redundant Check)**. -/
def FR1_Spec (step : StepRel) (inv : State → Prop) (retPC abortPC : BitVec 64)
    (outputCheckRan outputCheckAccepted keyIsolated redundantCheck : State → State → Prop)
    (spec : State → State → Prop) : Prop :=
  FR0_Spec step inv retPC abortPC outputCheckRan outputCheckAccepted spec ∧
  ∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t obs →
    keyIsolated s t ∧ redundantCheck s t

/-- **Canonical FR2 (Single-Fault Resistance, HIGH-D + LOW-2 closed)**:
    Under pinned `faultKindStep` and cycle-indexed `FaultedRunAt`, for every
    1-fault schedule `sched`, any faulted run either reaches `AbortAt abortPC`
    or agrees with the fault-free return state on all declared `outLocs` AND
    reaches `ReturnTo retPC`. -/
def FR2_Spec (step : StepRel) (inv : State → Prop) (retPC abortPC : BitVec 64)
    (outLocs : List Loc) : Prop :=
  retPC ≠ abortPC ∧
  ∀ (sched : FaultSchedule 1) (n : Nat) (s t₀ t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t₀ obs →
    FaultedRunAt step sched.events 0 n s t →
    AbortAt abortPC t ∨ (ReturnTo retPC t ∧ Agree outLocs t.regs t₀.regs)


/-! ## HIGH-E / HIGH-H Addition: Corrupt-Then-Execute `faultThenStep`,
    Program-Location `FR0_G`/`FR1_G`, & Non-Empty ABI-Output `FR2_G` -/

/-- **HIGH-H (corrupt-then-execute fault semantics)**:
    * `.skipInsn`: skips the instruction (advances PC by 4 without `step`).
    * `.regBitFlip i b`: flips bit `b` of `gpr[i]`, THEN executes `step`.
    * `.flagFlip f`: flips bit 0 of `PSTATE.f`, THEN executes `step`.
    * `.memBitFlip pa b`: flips bit `b` of `mem[pa]`, THEN executes `step`.
    * `.branchInvert`: executes `step s m`; if `m.regs._PC ≠ s.regs._PC + 4`,
      redirects PC to fallthrough `s.regs._PC + 4`, else jumps by `+ 8`. -/
def faultThenStep (step : StepRel) : FaultKind → StepRel
  | .skipInsn, s, t =>
      t = { s with regs := { s.regs with _PC := s.regs._PC + 4#64 } }
  | .regBitFlip i b, s, t =>
      step { s with regs := { s.regs with
              gpr := s.regs.gpr.set i (s.regs.gpr[i] ^^^ (1#64 <<< b.val)) } } t
  | .flagFlip f, s, t =>
      step { s with regs := { s.regs with
              PSTATE := f.set (f.get s.regs.PSTATE ^^^ BitVec.ofNat f.width 1)
                s.regs.PSTATE } } t
  | .memBitFlip pa b, s, t =>
      step { s with mem := match s.mem.get? pa with
              | some v => s.mem.insert pa (v ^^^ (1#8 <<< b.val))
              | none => s.mem } t
  | .branchInvert, s, t =>
      ∃ m : State, step s m ∧
        t = { m with regs := { m.regs with
              _PC := if m.regs._PC = s.regs._PC + 4#64 then s.regs._PC + 8#64
                     else s.regs._PC + 4#64 } }

/-- Cycle-indexed faulted execution using corrupt-then-execute `faultThenStep`. -/
inductive FaultedRunStep (step : StepRel) :
    List FaultEvent → Nat → Nat → State → State → Prop where
  | zero (cur : Nat) (s : State) : FaultedRunStep step [] cur 0 s s
  | normal {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      step s m → FaultedRunStep step evs (cur + 1) n m t →
      FaultedRunStep step evs cur (n + 1) s t
  | fault {ev : FaultEvent} {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      ev.cycle = cur → faultThenStep step ev.kind s m →
      FaultedRunStep step evs (cur + 1) n m t →
      FaultedRunStep step (ev :: evs) cur (n + 1) s t

/-- **Canonical FR0_G (HIGH-E + HIGH-H closed, refutes PlantGr4 P13)**:
    No caller-chosen `outputCheckRan`/`outputCheckAccepted` Props!
    1. `inv` is non-empty (`∃ s, inv s`), and `retPC`, `abortPC`, `checkPC`
       are pairwise distinct.
    2. Every return run (`RunToHalt step (ReturnTo retPC)`) passes through
       program location `checkPC` (`∃ c ∈ obs, c.1 = checkPC`) AND satisfies
       the functional specification `spec s t`.
    3. Rejection edge: if an execution reaches `checkPC` in a state `m` where
       `¬ spec s m`, any subsequent run to `{ReturnTo retPC ∨ AbortAt abortPC}`
       MUST abort (`AbortAt abortPC`), never return to `retPC`. -/
def FR0_G (step : StepRel) (inv : State → Prop)
    (checkPC retPC abortPC : BitVec 64) (spec : State → State → Prop) : Prop :=
  (∃ n s t obs, inv s ∧ RunToHalt step (ReturnTo retPC) n s t obs) ∧
  retPC ≠ abortPC ∧ checkPC ≠ retPC ∧ checkPC ≠ abortPC ∧
  (∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t obs →
    (∃ c ∈ obs, c.1 = checkPC) ∧ spec s t) ∧
  (∀ (k n : Nat) (s m t : State) (obs₁ obs₂ : TraceObs),
    inv s → RunNBeforeHalt step (ReturnTo retPC) k s m obs₁ →
    m.regs._PC = checkPC → ¬ spec s m →
    RunToHalt step (fun x => ReturnTo retPC x ∨ AbortAt abortPC x) n m t obs₂ →
    AbortAt abortPC t)

/-- **Canonical FR1_G (FR0_G + second redundant check location `checkPC₂`)**. -/
def FR1_G (step : StepRel) (inv : State → Prop)
    (checkPC₁ checkPC₂ retPC abortPC : BitVec 64)
    (spec : State → State → Prop) : Prop :=
  FR0_G step inv checkPC₁ retPC abortPC spec ∧
  checkPC₁ ≠ checkPC₂ ∧
  (∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t obs →
    ∃ c ∈ obs, c.1 = checkPC₂)

/-- **Canonical FR2_G (HIGH-E + HIGH-H closed)**:
    1. `inv` is non-empty, `retPC ≠ abortPC`, and ABI outputs are non-empty
       (`outLocs ≠ [] ∨ outMem ≠ []`, ruling out `outLocs := []`).
    2. Under corrupt-then-execute `FaultedRunStep`, every 1-fault schedule
       either reaches `AbortAt abortPC` or returns to `ReturnTo retPC` with
       both `Agree outLocs t.regs t₀.regs` AND equal memory on `outMem`. -/
def FR2_G (step : StepRel) (inv : State → Prop) (retPC abortPC : BitVec 64)
    (outLocs : List Loc) (outMem : List MemRegion) : Prop :=
  (∃ n s t obs, inv s ∧ RunToHalt step (ReturnTo retPC) n s t obs) ∧
  retPC ≠ abortPC ∧
  (outLocs ≠ [] ∨ outMem ≠ []) ∧
  ∀ (sched : FaultSchedule 1) (n : Nat) (s t₀ t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t₀ obs →
    FaultedRunStep step sched.events 0 n s t →
    AbortAt abortPC t ∨
    (ReturnTo retPC t ∧ Agree outLocs t.regs t₀.regs ∧
     ∀ pa : Nat, inMemRegions outMem pa → t.mem.get? pa = t₀.mem.get? pa)


/-! ## HIGH-L / LOW-8 Addition: Reference-Output `FR0_V2`/`FR1_V2` & Own-Halt `FR2_V2`

* **HIGH-L (Plant P20 closed)**: no free `spec : State → State → Prop`!
  The functional specification is fixed to `OutputsMatch refState outLocs outMem`
  over non-empty ABI outputs (`outLocs ≠ [] ∨ outMem ≠ []`), decided at
  `checkPC` by `checkVal : State → State → Bool` (`checkVal s m = true ↔
  OutputsMatch refState outLocs outMem s m`), with `FR1_V2` adding a second
  independent check `checkVal₂` at `checkPC₂ ≠ checkPC₁` that must agree with
  `checkVal₁` and abort on rejection.
* **LOW-8**: `FaultedRunToHalt` runs the faulted execution to its OWN halt
  (`AbortAt abortPC t ∨ ReturnTo retPC t`), so `skipInsn` returning one step
  early does not spill into caller code.
-/

/-- Fixed functional output-equality relation against reference state function
    `refState` on declared ABI register and memory outputs. -/
def OutputsMatch (refState : State → State) (outLocs : List Loc)
    (outMem : List MemRegion) (s t : State) : Prop :=
  Agree outLocs t.regs (refState s).regs ∧
  ∀ pa : Nat, inMemRegions outMem pa → t.mem.get? pa = (refState s).mem.get? pa

/-- **Canonical FR0_V2 (HIGH-L closed, refutes Plant P20 `spec := True`)**:
    1. Non-empty ABI outputs (`outLocs ≠ [] ∨ outMem ≠ []`) and reachable return.
    2. Pairwise distinct `checkPC`, `retPC`, `abortPC`.
    3. Decided check soundness: `checkVal s m = true ↔ OutputsMatch refState outLocs outMem s m`.
    4. Every return run passes through `checkPC` with `checkVal s m = true`
       and satisfies `OutputsMatch refState outLocs outMem s t`.
    5. Rejection edge: reaching `checkPC` with `checkVal s m = false` MUST
       reach `AbortAt abortPC` (never `ReturnTo retPC`). -/
def FR0_V2 (step : StepRel) (inv : State → Prop)
    (checkPC retPC abortPC : BitVec 64)
    (refState : State → State) (outLocs : List Loc) (outMem : List MemRegion)
    (checkVal : State → State → Bool) : Prop :=
  (outLocs ≠ [] ∨ outMem ≠ []) ∧
  (∃ n s t obs, inv s ∧ RunToHalt step (ReturnTo retPC) n s t obs) ∧
  retPC ≠ abortPC ∧ checkPC ≠ retPC ∧ checkPC ≠ abortPC ∧
  (∀ s m : State, checkVal s m = true ↔ OutputsMatch refState outLocs outMem s m) ∧
  (∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t obs →
    (∃ k m obs₁, k < n ∧ RunNBeforeHalt step (ReturnTo retPC) k s m obs₁ ∧
      m.regs._PC = checkPC ∧ checkVal s m = true) ∧
    OutputsMatch refState outLocs outMem s t) ∧
  (∀ (k n : Nat) (s m t : State) (obs₁ obs₂ : TraceObs),
    inv s → RunNBeforeHalt step (ReturnTo retPC) k s m obs₁ →
    m.regs._PC = checkPC → checkVal s m = false →
    RunToHalt step (fun x => ReturnTo retPC x ∨ AbortAt abortPC x) n m t obs₂ →
    AbortAt abortPC t)

/-- **Canonical FR1_V2 (HIGH-L closed)**: `FR0_V2` plus a second independent
    check at `checkPC₂ ≠ checkPC₁` with `checkVal₂` agreeing with `checkVal₁`
    and also aborting on rejection. -/
def FR1_V2 (step : StepRel) (inv : State → Prop)
    (checkPC₁ checkPC₂ retPC abortPC : BitVec 64)
    (refState : State → State) (outLocs : List Loc) (outMem : List MemRegion)
    (checkVal₁ checkVal₂ : State → State → Bool) : Prop :=
  FR0_V2 step inv checkPC₁ retPC abortPC refState outLocs outMem checkVal₁ ∧
  checkPC₁ ≠ checkPC₂ ∧ checkPC₂ ≠ retPC ∧ checkPC₂ ≠ abortPC ∧
  (∀ s m : State, checkVal₂ s m = checkVal₁ s m) ∧
  (∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t obs →
    ∃ k m obs₁, k < n ∧ RunNBeforeHalt step (ReturnTo retPC) k s m obs₁ ∧
      m.regs._PC = checkPC₂ ∧ checkVal₂ s m = true) ∧
  (∀ (k n : Nat) (s m t : State) (obs₁ obs₂ : TraceObs),
    inv s → RunNBeforeHalt step (ReturnTo retPC) k s m obs₁ →
    m.regs._PC = checkPC₂ → checkVal₂ s m = false →
    RunToHalt step (fun x => ReturnTo retPC x ∨ AbortAt abortPC x) n m t obs₂ →
    AbortAt abortPC t)

/-- **LOW-8**: cycle-indexed faulted execution stopping at the faulted run's
    OWN halt (`AbortAt abortPC t ∨ ReturnTo retPC t`). -/
inductive FaultedRunToHalt (step : StepRel) (retPC abortPC : BitVec 64) :
    List FaultEvent → Nat → Nat → State → State → Prop where
  | done (cur : Nat) {s : State} :
      (AbortAt abortPC s ∨ ReturnTo retPC s) →
      FaultedRunToHalt step retPC abortPC [] cur 0 s s
  | normal {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      ¬ (AbortAt abortPC s ∨ ReturnTo retPC s) →
      step s m → FaultedRunToHalt step retPC abortPC evs (cur + 1) n m t →
      FaultedRunToHalt step retPC abortPC evs cur (n + 1) s t
  | fault {ev : FaultEvent} {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      ¬ (AbortAt abortPC s ∨ ReturnTo retPC s) →
      ev.cycle = cur → faultThenStep step ev.kind s m →
      FaultedRunToHalt step retPC abortPC evs (cur + 1) n m t →
      FaultedRunToHalt step retPC abortPC (ev :: evs) cur (n + 1) s t

/-- **Canonical FR2_V2 (HIGH-H + LOW-8 closed)**: compares the faulted run at
    its OWN halt `k` (not forced to match fault-free step count `n`). -/
def FR2_V2 (step : StepRel) (inv : State → Prop) (retPC abortPC : BitVec 64)
    (outLocs : List Loc) (outMem : List MemRegion) : Prop :=
  (∃ n s t obs, inv s ∧ RunToHalt step (ReturnTo retPC) n s t obs) ∧
  retPC ≠ abortPC ∧
  (outLocs ≠ [] ∨ outMem ≠ []) ∧
  ∀ (sched : FaultSchedule 1) (n k : Nat) (s t₀ t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t₀ obs →
    FaultedRunToHalt step retPC abortPC sched.events 0 k s t →
    AbortAt abortPC t ∨
    (ReturnTo retPC t ∧ Agree outLocs t.regs t₀.regs ∧
     ∀ pa : Nat, inMemRegions outMem pa → t.mem.get? pa = t₀.mem.get? pa)


/-! ## HIGH-N / HIGH-O (V3) Addition: Positive-Size ABI `OutSpecWellFormed` &
    Canonical `FR0_V3`, `FR1_V3`, `FR2_V3` (ABI `ReturnFrom`, NO `retPC`) -/

/-- **HIGH-O (Plant P21/P22 closed)**: ABI output specification well-formedness:
    1. Non-empty (`outLocs ≠ [] ∨ outMem ≠ []`).
    2. `outLocs ⊆ abiReturnRegLocs` (`x0..x8`, ruling out callee-saved `[x28]`).
    3. Every declared memory output region has POSITIVE size (`0 < r.size`,
       ruling out `[⟨0, 0⟩]`).
    4. Bounded total bytes (`≤ maxDeclSecretMemBytes`). -/
def OutSpecWellFormed (outLocs : List Loc) (outMem : List MemRegion) : Prop :=
  (outLocs ≠ [] ∨ outMem ≠ []) ∧
  (∀ l ∈ outLocs, l ∈ abiReturnRegLocs) ∧
  (∀ r ∈ outMem, 0 < r.size) ∧
  totalMemRegionBytes outMem ≤ maxDeclSecretMemBytes

/-- **Canonical FR0_V3 (HIGH-N + HIGH-O closed, NO `retPC`)**. -/
def FR0_V3 (step : StepRel) (inv : State → Prop)
    (checkPC abortPC : BitVec 64)
    (refState : State → State) (outLocs : List Loc) (outMem : List MemRegion)
    (checkVal : State → State → Bool) : Prop :=
  OutSpecWellFormed outLocs outMem ∧
  (∃ n s t obs, inv s ∧ RunToHalt step (ReturnFrom s) n s t obs) ∧
  checkPC ≠ abortPC ∧
  (∀ s : State, inv s →
    ¬ ReturnFrom s s ∧ s.regs.gpr[30] ≠ abortPC ∧ s.regs.gpr[30] ≠ checkPC) ∧
  (∀ s m : State, checkVal s m = true ↔ OutputsMatch refState outLocs outMem s m) ∧
  (∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnFrom s) n s t obs →
    (∃ k m obs₁, k < n ∧ RunNBeforeHalt step (ReturnFrom s) k s m obs₁ ∧
      m.regs._PC = checkPC ∧ checkVal s m = true) ∧
    OutputsMatch refState outLocs outMem s t) ∧
  (∀ (k n : Nat) (s m t : State) (obs₁ obs₂ : TraceObs),
    inv s → RunNBeforeHalt step (ReturnFrom s) k s m obs₁ →
    m.regs._PC = checkPC → checkVal s m = false →
    RunToHalt step (fun x => ReturnFrom s x ∨ AbortAt abortPC x) n m t obs₂ →
    AbortAt abortPC t)

/-- **Canonical FR1_V3 (HIGH-N + HIGH-O closed, NO `retPC`)**. -/
def FR1_V3 (step : StepRel) (inv : State → Prop)
    (checkPC₁ checkPC₂ abortPC : BitVec 64)
    (refState : State → State) (outLocs : List Loc) (outMem : List MemRegion)
    (checkVal₁ checkVal₂ : State → State → Bool) : Prop :=
  FR0_V3 step inv checkPC₁ abortPC refState outLocs outMem checkVal₁ ∧
  checkPC₁ ≠ checkPC₂ ∧ checkPC₂ ≠ abortPC ∧
  (∀ s : State, inv s → s.regs.gpr[30] ≠ checkPC₂) ∧
  (∀ s m : State, checkVal₂ s m = checkVal₁ s m) ∧
  (∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnFrom s) n s t obs →
    ∃ k m obs₁, k < n ∧ RunNBeforeHalt step (ReturnFrom s) k s m obs₁ ∧
      m.regs._PC = checkPC₂ ∧ checkVal₂ s m = true) ∧
  (∀ (k n : Nat) (s m t : State) (obs₁ obs₂ : TraceObs),
    inv s → RunNBeforeHalt step (ReturnFrom s) k s m obs₁ →
    m.regs._PC = checkPC₂ → checkVal₂ s m = false →
    RunToHalt step (fun x => ReturnFrom s x ∨ AbortAt abortPC x) n m t obs₂ →
    AbortAt abortPC t)

/-- Cycle-indexed faulted execution stopping at `AbortAt abortPC` or
    `ReturnFrom entry` (no `retPC`). -/
inductive FaultedRunFrom (step : StepRel) (entry : State) (abortPC : BitVec 64) :
    List FaultEvent → Nat → Nat → State → State → Prop where
  | done (cur : Nat) {s : State} :
      (AbortAt abortPC s ∨ ReturnFrom entry s) →
      FaultedRunFrom step entry abortPC [] cur 0 s s
  | normal {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      ¬ (AbortAt abortPC s ∨ ReturnFrom entry s) →
      step s m → FaultedRunFrom step entry abortPC evs (cur + 1) n m t →
      FaultedRunFrom step entry abortPC evs cur (n + 1) s t
  | fault {ev : FaultEvent} {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      ¬ (AbortAt abortPC s ∨ ReturnFrom entry s) →
      ev.cycle = cur → faultThenStep step ev.kind s m →
      FaultedRunFrom step entry abortPC evs (cur + 1) n m t →
      FaultedRunFrom step entry abortPC (ev :: evs) cur (n + 1) s t

/-- **Canonical FR2_V3 (HIGH-N + HIGH-O + LOW-8 closed, NO `retPC`)**. -/
def FR2_V3 (step : StepRel) (inv : State → Prop) (abortPC : BitVec 64)
    (outLocs : List Loc) (outMem : List MemRegion) : Prop :=
  OutSpecWellFormed outLocs outMem ∧
  (∃ n s t obs, inv s ∧ RunToHalt step (ReturnFrom s) n s t obs) ∧
  (∀ s : State, inv s → ¬ ReturnFrom s s ∧ s.regs.gpr[30] ≠ abortPC) ∧
  ∀ (sched : FaultSchedule 1) (n k : Nat) (s t₀ t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnFrom s) n s t₀ obs →
    FaultedRunFrom step s abortPC sched.events 0 k s t →
    AbortAt abortPC t ∨
    (ReturnFrom s t ∧ Agree outLocs t.regs t₀.regs ∧
     ∀ pa : Nat, inMemRegions outMem pa → t.mem.get? pa = t₀.mem.get? pa)


/-! ## HIGH-P (V4) Addition: Canonical `FR0_V4`, `FR1_V4`, `FR2_V4` (`RunToReturn`) -/

/-- **Canonical FR0_V4 (HIGH-P + HIGH-N + HIGH-O closed)**:
    Uses `RunToReturn` (`isRetWord` required) and `x30 ∉ img`. -/
def FR0_V4 (img : List (BitVec 64 × BitVec 32)) (step : StepRel)
    (inv : State → Prop) (checkPC abortPC : BitVec 64)
    (refState : State → State) (outLocs : List Loc) (outMem : List MemRegion)
    (checkVal : State → State → Bool) : Prop :=
  OutSpecWellFormed outLocs outMem ∧
  (∃ n s t obs, inv s ∧ RunToReturn step img s n s t obs) ∧
  checkPC ≠ abortPC ∧
  (∀ s : State, inv s →
    ¬ ReturnFrom s s ∧ lookupImgWord img s.regs.gpr[30] = none ∧
    s.regs.gpr[30] ≠ abortPC ∧ s.regs.gpr[30] ≠ checkPC) ∧
  (∀ s m : State, checkVal s m = true ↔ OutputsMatch refState outLocs outMem s m) ∧
  (∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToReturn step img s n s t obs →
    (∃ k m obs₁, k < n ∧ RunNBeforeHalt step (ReturnFrom s) k s m obs₁ ∧
      m.regs._PC = checkPC ∧ checkVal s m = true) ∧
    OutputsMatch refState outLocs outMem s t) ∧
  (∀ (k n : Nat) (s m t : State) (obs₁ obs₂ : TraceObs),
    inv s → RunNBeforeHalt step (ReturnFrom s) k s m obs₁ →
    m.regs._PC = checkPC → checkVal s m = false →
    RunToHalt step (fun x => ReturnFrom s x ∨ AbortAt abortPC x) n m t obs₂ →
    AbortAt abortPC t)

/-- **Canonical FR1_V4 (HIGH-P + HIGH-N + HIGH-O closed)**. -/
def FR1_V4 (img : List (BitVec 64 × BitVec 32)) (step : StepRel)
    (inv : State → Prop) (checkPC₁ checkPC₂ abortPC : BitVec 64)
    (refState : State → State) (outLocs : List Loc) (outMem : List MemRegion)
    (checkVal₁ checkVal₂ : State → State → Bool) : Prop :=
  FR0_V4 img step inv checkPC₁ abortPC refState outLocs outMem checkVal₁ ∧
  checkPC₁ ≠ checkPC₂ ∧ checkPC₂ ≠ abortPC ∧
  (∀ s : State, inv s → s.regs.gpr[30] ≠ checkPC₂) ∧
  (∀ s m : State, checkVal₂ s m = checkVal₁ s m) ∧
  (∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToReturn step img s n s t obs →
    ∃ k m obs₁, k < n ∧ RunNBeforeHalt step (ReturnFrom s) k s m obs₁ ∧
      m.regs._PC = checkPC₂ ∧ checkVal₂ s m = true) ∧
  (∀ (k n : Nat) (s m t : State) (obs₁ obs₂ : TraceObs),
    inv s → RunNBeforeHalt step (ReturnFrom s) k s m obs₁ →
    m.regs._PC = checkPC₂ → checkVal₂ s m = false →
    RunToHalt step (fun x => ReturnFrom s x ∨ AbortAt abortPC x) n m t obs₂ →
    AbortAt abortPC t)

/-- **Canonical FR2_V4 (HIGH-P + HIGH-N + HIGH-O + LOW-8 closed)**. -/
def FR2_V4 (img : List (BitVec 64 × BitVec 32)) (step : StepRel)
    (inv : State → Prop) (abortPC : BitVec 64)
    (outLocs : List Loc) (outMem : List MemRegion) : Prop :=
  OutSpecWellFormed outLocs outMem ∧
  (∃ n s t obs, inv s ∧ RunToReturn step img s n s t obs) ∧
  (∀ s : State, inv s →
    ¬ ReturnFrom s s ∧ lookupImgWord img s.regs.gpr[30] = none ∧
    s.regs.gpr[30] ≠ abortPC) ∧
  ∀ (sched : FaultSchedule 1) (n k : Nat) (s t₀ t : State) (obs : TraceObs),
    inv s → RunToReturn step img s n s t₀ obs →
    FaultedRunFrom step s abortPC sched.events 0 k s t →
    AbortAt abortPC t ∨
    (ReturnFrom s t ∧ Agree outLocs t.regs t₀.regs ∧
     ∀ pa : Nat, inMemRegions outMem pa → t.mem.get? pa = t₀.mem.get? pa)


/-! ## HIGH-Q (V5) Addition: Canonical `FR0_V5`, `FR1_V5`, `FR2_V5` (`∀-liveness`) -/

def FR0_V5 (img : List (BitVec 64 × BitVec 32)) (step : StepRel)
    (inv : State → Prop) (checkPC abortPC : BitVec 64)
    (refState : State → State) (outLocs : List Loc) (outMem : List MemRegion)
    (checkVal : State → State → Bool) : Prop :=
  FR0_V4 img step inv checkPC abortPC refState outLocs outMem checkVal ∧
  (∀ s : State, inv s → ∃ n t obs, RunToReturn step img s n s t obs)

def FR1_V5 (img : List (BitVec 64 × BitVec 32)) (step : StepRel)
    (inv : State → Prop) (checkPC₁ checkPC₂ abortPC : BitVec 64)
    (refState : State → State) (outLocs : List Loc) (outMem : List MemRegion)
    (checkVal₁ checkVal₂ : State → State → Bool) : Prop :=
  FR1_V4 img step inv checkPC₁ checkPC₂ abortPC refState outLocs outMem checkVal₁ checkVal₂ ∧
  (∀ s : State, inv s → ∃ n t obs, RunToReturn step img s n s t obs)

def FR2_V5 (img : List (BitVec 64 × BitVec 32)) (step : StepRel)
    (inv : State → Prop) (abortPC : BitVec 64)
    (outLocs : List Loc) (outMem : List MemRegion) : Prop :=
  FR2_V4 img step inv abortPC outLocs outMem ∧
  (∀ s : State, inv s → ∃ n t obs, RunToReturn step img s n s t obs)

end CertiFFI.Grades
