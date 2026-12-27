/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunMT

/-!
# Thin Foundational Interface: N-thread runs with barrier events (Lane CO, O-RunBarriers)

Definitions ONLY (zero proofs, zero tactics, chip-agnostic per D1629; Rule 7).

The byte-level run carrier `RunEv R` has no barrier events, so a reader's `DMB LD` between two
loads (the vDSO seqlock reader) is invisible to `aarch64.cat`'s `bob`. This interface adds the
barriers of each cycle step as events:

* `bars i`: the barrier kinds of cycle step `i`, in log order. They are NOT free evidence
  (burn-5 r4 B1). Every consumer takes `bars := Bridge.runBars R`, the barriers of the cycle's Sail
  log, and the C2 premise with that choice built in is `MemModelSeqlockRun.ConformsRunMTBarSail`.
  Statements here over arbitrary `bars` are internal lemmas.
* `RunEvB R bars`: the byte events of `RunEv R` and one event per barrier.
* `runBaseEvB`: byte events keep `runBaseEvMT`; a barrier event has kind `.barrier k`, the agent
  id of its cycle's thread, and no location.
* `runPoMTB`: `runPoMT` on byte events; a barrier is `po`-after every event of an earlier cycle of
  the same thread and `po`-before every event of a later one; barriers of one cycle are ordered by
  log position. A barrier and a byte event of the SAME cycle are not `po`-related (conservative:
  fewer `po` edges make the realisation premise weaker; EL0 barrier instructions have no memory
  access).
* `RealizesRunMTBar`, `BlocksAtAtomicMTB`: as `RealizesRunMT`, `BlocksAtAtomicMT` over `RunEvB`
  (barriers are user events of their cycle).
-/

open IsaWitness.Std.MemModel.Conformance (AtomicAgent HwRunTrace)
namespace CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- Barrier events only on cycle steps. -/
def BarsOnCycles (R : HwRunTrace) (bars : Nat → List BarrierKind) : Prop :=
  ∀ (i : Fin R.steps.length) (who : AtomicAgent) (ws : List (Addr × BitVec 8)),
    R.steps[i] = .atomic who ws → bars i.val = []

/-- Events of a run with barriers: byte events and barrier events. -/
inductive RunEvB (R : HwRunTrace) (bars : Nat → List BarrierKind) : Type where
  | mem (e : RunEv R)
  | bar (i : Fin R.steps.length) (k : Fin (bars i.val).length)

/-- Step index of an event (`none` for initial writes). -/
def RunEvB.stepIdx {R : HwRunTrace} {bars : Nat → List BarrierKind} : RunEvB R bars → Option Nat
  | .mem e => e.stepIdx.map Fin.val
  | .bar i _ => some i.val

/-- A user event: a byte event of a cycle step, or a barrier. -/
def RunEvB.IsUser {R : HwRunTrace} {bars : Nat → List BarrierKind} : RunEvB R bars → Prop
  | .mem e => RunEv.IsUser e
  | .bar _ _ => True

/-- Cycle steps `i` and `j` of the same user thread. -/
def sameThreadCycles (R : HwRunTrace) (thr : Nat → Nat) (i j : Fin R.steps.length) : Prop :=
  match R.steps[i], R.steps[j] with
  | .cycle _, .cycle _ => thr i.val = thr j.val
  | _, _ => False

/-- Event metadata: `runBaseEvMT` on byte events; a barrier has kind `.barrier k`, its cycle's
agent id `2 * thr i`, and no location. -/
def runBaseEvB (R : HwRunTrace) (thr : Nat → Nat) (bars : Nat → List BarrierKind) :
    RunEvB R bars → Event
  | .mem e => runBaseEvMT R thr e
  | .bar i k => { kind := .barrier (bars i.val)[k], tid := some (2 * thr i.val), size := 0 }

/-- Program order with barriers (see the module doc). -/
def runPoMTB (R : HwRunTrace) (thr : Nat → Nat) (bars : Nat → List BarrierKind) :
    Rel (RunEvB R bars)
  | .mem a, .mem b => runPoMT R thr a b
  | .mem a, .bar j _ => ∃ i, a.stepIdx = some i ∧ i.val < j.val ∧ sameThreadCycles R thr i j
  | .bar i _, .mem b => ∃ j, b.stepIdx = some j ∧ i.val < j.val ∧ sameThreadCycles R thr i j
  | .bar i k1, .bar j k2 =>
      (i = j ∧ k1.val < k2.val) ∨ (i.val < j.val ∧ sameThreadCycles R thr i j)

/-- A per-cycle relation lifted to byte events (barriers are related by none). -/
def liftCycleRelB (R : HwRunTrace) (bars : Nat → List BarrierKind)
    (rel : ∀ tr : HwTrace, Rel tr.carrier) : Rel (RunEvB R bars)
  | .mem a, .mem b => liftCycleRel R rel a b
  | _, _ => False

/-- N-thread realisation with barrier events: as `RealizesRunMT`, over `RunEvB`. -/
def RealizesRunMTBar (v : Variant) (R : HwRunTrace) (thr : Nat → Nat)
    (bars : Nat → List BarrierKind) (ex : CandidateExec (RunEvB R bars)) : Prop :=
  BarsOnCycles R bars ∧
  ex.ev = runBaseEvB R thr bars ∧
  ex.po = runPoMTB R thr bars ∧
  ex.rmw = liftCycleRelB R bars (fun tr => tr.base.rmw) ∧
  ex.amo = liftCycleRelB R bars (fun tr => tr.base.amo) ∧
  ex.lxsx = liftCycleRelB R bars (fun tr => tr.base.lxsx) ∧
  ex.sm = liftCycleRelB R bars (fun tr => tr.base.sm) ∧
  ex.iicoData = liftCycleRelB R bars (fun tr => tr.base.iicoData) ∧
  ex.iicoCtrl = liftCycleRelB R bars (fun tr => tr.base.iicoCtrl) ∧
  ex.iicoOrder = liftCycleRelB R bars (fun tr => tr.base.iicoOrder) ∧
  (∀ w r, ex.rf w r → (ex.ev w).val = (ex.ev r).val) ∧
  (∀ r, ex.R r → ∃ w, ex.rf w r) ∧
  (∀ a b, ex.co a b → (ex.ev b).tid.isSome = true) ∧
  ex.WellFormed v

/-- Step-boundary order with an atomic step on at least one side (as `atomicBoundaryOrderMT`). -/
def atomicBoundaryOrderMTB (R : HwRunTrace) (bars : Nat → List BarrierKind) :
    Rel (RunEvB R bars) := fun a b =>
  ∃ i j, a.stepIdx = some i ∧ b.stepIdx = some j ∧ i < j ∧ (¬ a.IsUser ∨ ¬ b.IsUser)

/-- The atomic-step boundary premise over `RunEvB` (same assumption and caveats as
`BlocksAtAtomicMT`: one atomic step per kernel store for the vDSO). -/
def BlocksAtAtomicMTB (v : Variant) (R : HwRunTrace) (bars : Nat → List BarrierKind)
    (ex : CandidateExec (RunEvB R bars)) : Prop :=
  Irreflexive (rPlus (rUnion (Cat.ob v ex) (atomicBoundaryOrderMTB R bars)))

/-- The writer order on runs: step order between events of atomic steps (the kernel's
per-store steps). -/
def atomicStepOrderB (R : HwRunTrace) (bars : Nat → List BarrierKind) : Rel (RunEvB R bars) :=
  fun a b => ∃ i j, a.stepIdx = some i ∧ b.stepIdx = some j ∧ i < j ∧ ¬ a.IsUser ∧ ¬ b.IsUser

end
end CertiFFI.Card.Rules.Std.MemModel.Conformance
