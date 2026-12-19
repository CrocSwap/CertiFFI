/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Core.Interface.Vocab

/-!
# Security Grades Observer Interface (D1634, Deliverable 1, [F])

Chip-agnostic architectural observer extending `IsaWitness.Std.CT.slot` to cover
explicit stores (payload erased), exceptions/faults (`takeException`,
`returnException`), barriers, cache maintenance, and TLBI.
-/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace CertiFFI.Grades
set_option autoImplicit false

/-- Erase the written payload of any memory-write event (explicit stores,
    translation-table AF/DBM updates, etc.), preserving PA, size, VA, access
    kind, and tag. -/
def gradeEraseValue : Event → Event
  | .memWrite pa n va k _ tag => .memWrite pa n va k none tag
  | e => e

/-- Extended per-event slot covering all architectural events: fetches, TTW
    reads/writes, explicit loads, explicit stores (payload erased), exceptions
    and faults (`takeException`, `returnException`), barriers, cache ops, and
    TLBI. -/
def gradeSlot : Event → Option Event
  | e@(.translationStart _) => some e
  | e@(.translationEnd _) => some e
  | e@(.memRead _ _ _ _ _) => some e
  | e@(.memWrite _ _ _ _ _ _) => some (gradeEraseValue e)
  | e@(.barrier _) => some e
  | e@(.barrierExt _) => some e
  | e@(.cacheOp _) => some e
  | e@(.tlbi _) => some e
  | e@(.takeException _) => some e
  | e@(.returnException _) => some e

/-- Every event in `es` is covered by `gradeSlot` (ruling out silent drops). -/
def GradeCovered (es : List Event) : Prop := none ∉ es.map gradeSlot

/-- Append-only event delta for one cycle (matches `IsaWitness.Std.Leak.eventDelta`). -/
def gradeEventDelta (s t : State) : List Event :=
  (t.events.extract s.events.size t.events.size).toList

/-- Cut witness for one cycle: `t.events = s.events ++ es` and every event is covered. -/
def GradeCut (s t : State) (es : List Event) : Prop :=
  t.events.toList = s.events.toList ++ es ∧ GradeCovered es

/-- Per-cycle observation: input PC and payload-erased event delta (agrees with
    `IsaWitness.Std.Leak.cycleLeak`). -/
abbrev CycleObs := BitVec 64 × List Event

/-- Compute the per-cycle observation from pre-state `s` to post-state `t`. -/
def gradeCycleObs (s t : State) : CycleObs :=
  (s.regs._PC, (gradeEventDelta s t).map gradeEraseValue)

/-- Multi-cycle observation trace. -/
abbrev TraceObs := List CycleObs

/-- Abstract single-cycle transition relation (instantiated in ModelIface/Release
    to Sail `__TopLevel` or `FormsStepAll.formsStep_all`). -/
abbrev StepRel := State → State → Prop

/-- `n`-step execution producing per-cycle trace `obs` in execution order. -/
inductive RunN (step : StepRel) : Nat → State → State → TraceObs → Prop where
  | zero (s : State) : RunN step 0 s s []
  | succ {n : Nat} {s m t : State} {obs : TraceObs} :
      step s m → RunN step n m t obs → RunN step (n + 1) s t (gradeCycleObs s m :: obs)


/-! ## D1 Fix Additions: Tag Erasure, TimingRec Mapping & Full Runs (Additive)

* **LOW-1 (tag erasure)**: `gradeEraseValue` above preserves the MTE allocation
  tag (`tag : Option Bool`); `gradeEraseFull` erases both `value` and `tag` to
  `none`, and `GradeTimingRec.ofEvent` projects to a payload- and tag-free
  timing record.
* **LOW-2 (`GradeCovered`)**: because `gradeSlot` handles all 10 `Event`
  constructors (unlike the narrower `IsaWitness.Std.CT.slot`), `GradeCovered`
  is a tautology (`gradeCovered_all` in `Lift.lean`) acting as a completeness
  guard if new `Event` constructors are added.
* **MED-1 (`TimingRec` / `OrderedEventV2`)**: `GradeTimingRec` and
  `gradeTimingObs` correspond to `TimingRec` over `OrderedEventV2` in
  `security-grades-approved.md` (and `IsaWitness.Std.Leak.ObsItem` without
  importing `Leak.Internal` per C8).
* **HIGH-1 (`RunToHalt`)**: full execution to a named return/halt predicate.
-/

/-- Erase BOTH written payload (`value`) and allocation tag (`tag`) of any
    memory-write event. -/
def gradeEraseFull : Event → Event
  | .memWrite pa n va k _ _ => .memWrite pa n va k none none
  | e => e

/-- Per-cycle observation with both write payload and allocation tag erased. -/
def gradeCycleObsFull (s t : State) : CycleObs :=
  (s.regs._PC, (gradeEventDelta s t).map gradeEraseFull)

/-- Payload- and tag-free typed timing record (`TimingRec` over `OrderedEventV2`
    in `security-grades-approved.md`; matches `IsaWitness.Std.Leak.ObsItem`). -/
inductive GradeTimingRec where
  | fetch (pa size : Nat)
  | walkRead (pa size : Nat)
  | flagUpdate (pa size : Nat)
  | dataRead (va : Option Nat) (pa size : Nat)
  | dataWrite (va : Option Nat) (pa size : Nat)
  | archRead (pa size : Nat)
  | archWrite (pa size : Nat)
  | barrier (e : Event)
  | cacheOp (e : Event)
  | tlbi (e : Event)
  | translation (e : Event)
  | exception (e : Event)

/-- Project a Sail `Event` to its payload- and tag-free `GradeTimingRec`. -/
def GradeTimingRec.ofEvent : Event → GradeTimingRec
  | .memRead pa n _ (.AK_ifetch _) _ => .fetch pa n
  | .memRead pa n _ (.AK_ttw _) _ => .walkRead pa n
  | .memRead pa n va (.AK_explicit _) _ => .dataRead va pa n
  | .memRead pa n _ (.AK_arch _) _ => .archRead pa n
  | .memWrite pa n _ (.AK_ttw _) _ _ => .flagUpdate pa n
  | .memWrite pa n va (.AK_explicit _) _ _ => .dataWrite va pa n
  | .memWrite pa n _ _ _ _ => .archWrite pa n
  | e@(.barrier _) => .barrier e
  | e@(.barrierExt _) => .barrier e
  | e@(.cacheOp _) => .cacheOp e
  | e@(.tlbi _) => .tlbi e
  | e@(.translationStart _) => .translation e
  | e@(.translationEnd _) => .translation e
  | e@(.takeException _) => .exception e
  | e@(.returnException _) => .exception e

/-- Typed per-cycle timing observation (`TimingRec` over `OrderedEventV2`). -/
def gradeTimingObs (s t : State) : BitVec 64 × List GradeTimingRec :=
  (s.regs._PC, (gradeEventDelta s t).map GradeTimingRec.ofEvent)

/-- Full run to a named halt/return predicate `halt`: stops at the first state
    satisfying `halt`, recording step count `n`, final state `t`, and per-cycle
    trace `obs`. -/
inductive RunToHalt (step : StepRel) (halt : State → Prop) :
    Nat → State → State → TraceObs → Prop where
  | done {s : State} : halt s → RunToHalt step halt 0 s s []
  | step {n : Nat} {s m t : State} {obs : TraceObs} :
      ¬ halt s → step s m → RunToHalt step halt n m t obs →
      RunToHalt step halt (n + 1) s t (gradeCycleObs s m :: obs)


/-! ## HIGH-F Addition: Memory-Bound Instruction Word Reader -/

/-- Read a 32-bit little-endian instruction word from physical memory `mem`
    at byte address `pa`. -/
def readWord32 (mem : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) : Option (BitVec 32) :=
  match mem.get? pa, mem.get? (pa + 1), mem.get? (pa + 2), mem.get? (pa + 3) with
  | some b0, some b1, some b2, some b3 =>
    some (b3.zeroExtend 32 <<< 24 ||| b2.zeroExtend 32 <<< 16 |||
          b1.zeroExtend 32 <<< 8  ||| b0.zeroExtend 32)
  | _, _, _, _ => none


/-! ## HIGH-P (V4) Addition: Return-Instruction Classifier & Word Lookup -/

/-- Architectural return instructions: `RET`, `RETAA`, `RETAB`, `ERET`,
    `ERETAA`, `ERETAB`. -/
def isRetWord (w : BitVec 32) : Bool :=
  ((w &&& 0xfffff000#32) == 0xd65f0000#32) ||
  (w == 0xd69f03e0#32) || (w == 0xd69f0bff#32) || (w == 0xd69f0fff#32)

/-- Deterministic lookup of the 32-bit instruction word at `pc` in `img`. -/
def lookupImgWord : List (BitVec 64 × BitVec 32) → BitVec 64 → Option (BitVec 32)
  | [], _ => none
  | (a, w) :: rest, pc => if a == pc then some w else lookupImgWord rest pc


/-! ## MED-V1 Addition: Step Determinism (`StepDet`) -/

/-- Determinism of a single-cycle transition relation (satisfied by
    `modelCycleStep real`, closing MED-V1 nondeterministic-branch escape). -/
def StepDet (step : StepRel) : Prop :=
  ∀ s t u : State, step s t → step s u → t = u

end CertiFFI.Grades
