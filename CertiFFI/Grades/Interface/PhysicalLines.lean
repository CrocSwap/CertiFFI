/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import CertiFFI.Card.Bridge.ModelIface.Step.Interface.Observation
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.CacheGeometry

@[expose] public noncomputable section

namespace CertiFFI.Grades.Observation
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false

/-- The line-granular physical access trace of a delta: (set, is-write) per byte range, in order. -/
def lineTrace (G : CacheGeometry) (es : List Event) : List (Nat × Bool) :=
  es.flatMap fun e => (readBytes e).map (fun pa => (G.setOf pa, false)) ++
    (writeBytes e).map (fun pa => (G.setOf pa, true))

/-- Event deltas of consecutive cuts of an execution. -/
def deltas : List State → List (List Event)
  | s :: t :: rest => eventDelta s t :: deltas (t :: rest)
  | _ => []

/-- The per-cycle line trace of a run, each cycle at its own core's geometry. `cores` lists the core
    of each cycle
(C6 binds it to `CertiFFI.IM.IMEventAt.core` of the indexed piece containing that cycle; for GB10,
`gb10CoreView.Core = Fin
    gb10.peCount`). This is the COMMITTED (architectural) trace: the model's events only. -/
def lineTraceAt {Core : Type} (G : Core → CacheGeometry) (cores : List Core)
    (run : List State) :
    List (Core × List (Nat × Bool)) :=
  List.zipWith (fun c es => (c, lineTrace (G c) es)) cores (deltas run)

/-- A per-cycle physical line trace of a run on a core schedule: every line the physical PE touched
    in each cycle,
including speculative, prefetch and walk-cache activity. Opaque hardware data, like `hwLeak`. -/
abbrev PhysLines (Core : Type) := List Core → List State → List (Core × List (Nat × Bool))

/-- **L5-B `HwLeakOfPhysLinesAt`** (observer-model premise). STATUS: ratified, Doug
    2026-12-06T22:20Z, as
`HwLeakOfLinesAt`, here stated over the PHYSICAL line trace so that uptake is a separate premise
(`HwUptakeCommitted`, ratified 2026-12-07T01:47Z). The hardware's timing-visible leakage of an
    execution
scheduled on `cores` is a function of the public initial microarchitectural state and the per-cycle
    physical
(core, line trace). The core schedule is a public input (C6-DRIVE).
SCOPE (Doug's ruling): the observer is cache line occupancy only. It EXCLUDES resource contention
    (execution
ports, functional units, interconnect), operand-dependent instruction timing (including DIT
    off), DRAM row and bank
effects, and power or EM channels. -/
def HwLeakOfPhysLinesAt {L Micro Core : Type} (micro : State → Micro)
    (phys : PhysLines Core)
    (hwLeak : List Core → List State → L) : Prop :=
  ∃ F : Micro → List (Core × List (Nat × Bool)) → L, ∀ (cores : List Core) (s : State)
      (rest : List State),
    cores.length = (deltas (s :: rest)).length →
      hwLeak cores (s :: rest) = F (micro s) (phys cores (s :: rest))

/-- **L5 `PublicInitialMicro`** (deployment assumption). STATUS: ratified, Doug 2026-12-06T22:20Z,
    as an explicit
deployment assumption only (no hardware or architectural grounding claimed). The two compared
    executions start
from the same microarchitectural state
    (no secret-dependent co-resident cache or predictor state at window start:
flush or partitioning). A hypothesis where C6 composes. -/
def PublicInitialMicro {Micro : Type} (micro : State → Micro)
    (s1 s2 : State) : Prop := micro s1 = micro s2

/-- **L5-B `HwUptakeCommitted`** (uptake, scoped form). STATUS: ratified, Doug 2026-12-07T01:47Z
    (U1); the r4
same-history form was not ratified, and the modelled alternative
    (every physical access a function of public data and
the committed trace) was dropped. The physical line trace considered by the claim is exactly the
committed
model trace on the scheduled PE. Scope: the C6 claim covers the leakage of COMMITTED accesses only.
    Speculative
accesses (including Spectre-class transient loads and stores), hardware prefetches, and
    timing-visible walk
activity beyond the committed walk reads (walk caches, TLB fills) are OUTSIDE the claim and are
    listed as residual
channels. `phys` is then the committed-access component of the physical trace. -/
def HwUptakeCommitted {Core : Type} (G : Core → CacheGeometry)
    (phys : PhysLines Core) : Prop :=
  ∀ (cores : List Core) (run : List State), cores.length = (deltas run).length →
    phys cores run = lineTraceAt G cores run

/-- **`HwLeakOfLinesAt`** (r5: DERIVED, no longer a premise). The leakage is a function of the
    public initial
microstate and the committed per-cycle line trace. C6 consumes this form. It follows from the
    observer premise and
committed uptake (`hwLeakOfLinesAt_of_committed`). -/
def HwLeakOfLinesAt {L Micro Core : Type} (G : Core → CacheGeometry)
    (micro : State → Micro)
    (hwLeak : List Core → List State → L) : Prop :=
  ∃ F : Micro → List (Core × List (Nat × Bool)) → L, ∀ (cores : List Core) (s : State)
      (rest : List State),
    cores.length = (deltas (s :: rest)).length →
      hwLeak cores (s :: rest) = F (micro s) (lineTraceAt G cores (s :: rest))

/-- Hardware descriptor writes of a delta: the translation-table-walk writes (address and value). -/
def ttwWrites (es : List Event) : List (Nat × Option (List Bool)) :=
  es.filterMap fun
    | .memWrite pa n _ (.AK_ttw _) v _ => some (pa, v.map fun b => (List.range (8 * n)).map
                                                b.getLsbD)
    | _ => none

/-- **L5-B `HwFlagUpdatesArch`** (hardware contract; L2 supplies FEAT_HAFDBS / HAFT presence).
    STATUS: ratified,
Doug 2026-12-06T22:20Z, as an architectural premise
    (FEAT_HAFDBS updates are defined by the Arm ARM; the GB10
release controls set TCR_EL2.HA = HD = 1). The hardware's
own AF/dirty-state descriptor updates of an execution (`hwFlags`, observed on the physical machine)
    are exactly
the model's translation-table-walk writes, i.e. the leaf update of an allowed result of
    `Translate.translate`. -/
def HwFlagUpdatesArch (hwFlags : List State → List (List (Nat × Option (List Bool)))) :
    Prop :=
  ∀ run : List State, hwFlags run = (deltas run).map ttwWrites

end CertiFFI.Grades.Observation
