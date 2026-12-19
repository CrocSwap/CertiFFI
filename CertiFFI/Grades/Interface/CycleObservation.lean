/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import CertiFFI.Card.Bridge.ModelIface.Step.Interface.Observation
public import CertiFFI.Card.Bridge.ModelIface.Core.Interface.Model

@[expose] public noncomputable section

namespace CertiFFI.Grades.Observation
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false

/-- Bytes read by non-data accesses (instruction fetch, translation-table walk, other architectural
    reads). -/
def nonDataReadBytes (es : List Event) : List Nat :=
  es.flatMap fun
    | e@(.memRead _ _ _ k _) => if isExplicit k then [] else readBytes e
    | _ => []

/-- Writes that can carry task content. AF/DBM descriptor updates are
determined by the paired translation input and stay public. -/
def contentWrittenBytes (events : List Event) : List Nat :=
  events.flatMap fun
    | .memWrite _ _ _ (.AK_ttw _) _ _ => []
    | event => writeBytes event

/-- The virtual-address trace of the data accesses: what the IM step observation
    (`StepObs.accesses`) records. -/
def dataVATrace (es : List Event) : List (Option Nat × Nat × Bool) :=
  es.filterMap fun
    | .memRead _ n va k _ => if isExplicit k then some (va, n, false) else none
    | .memWrite _ n va k _ _ => if isExplicit k then some (va, n, true) else none
    | _ => none

/-- Maintenance operations in order, with their pre-translation operands: cache maintenance (EL0 can
    issue
`DC CVAU`, `DC CIVAC`, `IC IVAU` and others when the OS enables them, from a register-held VA and
    with no explicit
load or store, so `dataVATrace` misses them), and TLB invalidation kept whole (EL0 cannot issue
    it). -/
def maintTrace (es : List Event) : List (CacheOperands ⊕ TLBIInfo) :=
  es.filterMap fun
    | .cacheOp r => some (.inl (cacheOperands r))
    | .tlbi op => some (.inr op)
    | _ => none

/-- Statement of EL0 observation preservation for two cycles with TLB modelling off.
The first cycle's fetch and walk reads must avoid secret bytes. The cycles must agree on
virtual data accesses, maintenance operands and the next PC. Maintenance equality needs
a separate justification because the virtual data trace omits it. Writes can grow the
secret domain, while matched descriptor updates stay public. -/
def UserCycleLeakDetermined (real : Type) [SailReal real] : Prop :=
  ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
    s1.regs.PSTATE.EL = 0#2 → Register.__tlb_enabled.get s1.regs = false →
    LowEq D s1 s2 →
    (__TopLevel (real := real) () : SailM Unit) s1 = .ok () t1 →
    (__TopLevel (real := real) () : SailM Unit) s2 = .ok () t2 →
    (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
    dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
    maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
    t1.regs._PC = t2.regs._PC →
    cycleLeak s1 t1 = cycleLeak s2 t2 ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

end CertiFFI.Grades.Observation
