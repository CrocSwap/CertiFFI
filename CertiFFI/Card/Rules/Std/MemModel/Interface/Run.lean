/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.Thread

/-!
# Thin Foundational Interface for Run-Level Memory Conformance (Option B, B2, Rule 7)

Definitions ONLY (zero proofs, zero tactics, 100% chip-agnostic per D1629) so both
`IsaWitness.Std.MemModel.Conformance` and `IsaWitness.Std.MemModel.Bridge.*` can share
`AtomicAgent`, `HwRunStep`, `HwRunTrace`, `RunChainObligation`, `OSAtomicObligation`,
and the Option B multi-agent run-level interface (`RunEv`, `RealizesRunV2`,
`ConformsRunV2`, `boundaryOrder`, `BlocksAtBoundaries`, `ConformsRunV2B`).

Guards (reviewer-2, `docs/memmodel/O-LINUX-B.md`):
* `RealizesRunV2` leaves BOTH `rf` and `co` existential (constrained only by `WellFormed`
  and init-write minimality, never pre-fixed to linearized order).
* Each atomic step `i` gets its own `tid := some (i.val + 1)` (distinct from user `tid = 0`
  and from every other atomic step `j ≠ i`), so cross-step communication involving any atomic
  step is external (`ext`, hence in `Cat.obs ⊆ Cat.ob`).
* `BlocksAtBoundaries` is `Irreflexive (rPlus (rUnion (Cat.ob v ex) (boundaryOrder R)))`:
  `Cat.ob` is acyclic together with step-boundary order for external atomic writes (satisfiable
  even when steps touch unrelated addresses, unlike requiring `Cat.ob` to contain `boundaryOrder`).
-/

namespace CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- Who performs an atomic (non-cycle) step of a run: the OS on the thread's behalf (an exception
entry up to its return), or the environment (another agent: timer page, page-table flags, …). -/
inductive AtomicAgent where
  | os
  | env
  deriving DecidableEq

/-- One step of a run: a hardware cycle (its observed trace), or an atomic OS/environment step
with the bytes it writes. -/
inductive HwRunStep where
  | cycle (tr : HwTrace)
  | atomic (who : AtomicAgent) (writes : List (Addr × BitVec 8))

/-- A run as observed: the initial memory and its steps in order. -/
structure HwRunTrace where
  init : Addr → BitVec 8
  steps : List HwRunStep

/-- Apply byte writes to a memory, in order (later writes win). -/
def applyWrites (m : Addr → BitVec 8) (ws : List (Addr × BitVec 8)) : Addr → BitVec 8 :=
  ws.foldl (fun m w => fun a => if a = w.1 then w.2 else m a) m

/-- The memory after a step, given the memory before it; `endMem tr` is a cycle's end memory. -/
def stepMem (endMem : HwTrace → Addr → BitVec 8) (m : Addr → BitVec 8) :
    HwRunStep → Addr → BitVec 8
  | .cycle tr => endMem tr
  | .atomic _ ws => applyWrites m ws

/-- The sequential memory before step `i` of `R`. -/
def memAt (endMem : HwTrace → Addr → BitVec 8) (R : HwRunTrace) (i : Nat) : Addr → BitVec 8 :=
  (R.steps.take i).foldl (stepMem endMem) R.init

/-- **O-RunChain** (named under option A; generic, no OS content): in every executed run, each
cycle starts from the sequential memory the previous steps left. `startMem tr` is the memory the
trace `tr` starts from; `endMem tr` the memory it ends with. -/
def RunChainObligation (ExecutesRun : HwRunTrace → Prop)
    (startMem endMem : HwTrace → Addr → BitVec 8) : Prop :=
  ∀ R : HwRunTrace, ExecutesRun R → ∀ (i : Nat) (tr : HwTrace),
    R.steps[i]? = some (.cycle tr) → startMem tr = memAt endMem R i

/-- **O-OSAtomic** (named): in every executed run, every atomic step satisfies the OS contract's
step relation `StepOK R i` (Linux: OSWitness `KernelStep ∨ EnvAtomicStep`). -/
def OSAtomicObligation (ExecutesRun : HwRunTrace → Prop) (StepOK : HwRunTrace → Nat → Prop) :
    Prop :=
  ∀ R : HwRunTrace, ExecutesRun R →
    ∀ (i : Nat) (who : AtomicAgent) (ws : List (Addr × BitVec 8)),
      R.steps[i]? = some (.atomic who ws) → StepOK R i

/-- Per-step non-init event carrier (lives in `Type 0`). -/
abbrev HwRunStep.evType : HwRunStep → Type
  | .cycle tr => { e : tr.carrier // (tr.base.ev e).tid.isSome = true }
  | .atomic _ ws => Fin ws.length

/-- Multi-agent event carrier of a run `R` (lives in `Type 0`): shared initial writes (`R.init`)
plus the non-init user events of each cycle and size-1 external writes of each atomic step. -/
inductive RunEv (R : HwRunTrace) : Type where
  | init (a : Addr)
  | step (i : Fin R.steps.length) (e : (R.steps[i]).evType)

/-- Step index of a non-init event of `R` (`none` for initial writes). -/
def RunEv.stepIdx {R : HwRunTrace} : RunEv R → Option (Fin R.steps.length)
  | .init _ => none
  | .step i _ => some i

/-- Whether an event of `R` is an external atomic OS/environment write. -/
def RunEv.isAtomic {R : HwRunTrace} : RunEv R → Bool
  | .init _ => false
  | .step i _ =>
      match R.steps[i] with
      | .atomic _ _ => true
      | .cycle _ => false

/-- Architectural event metadata for one step event. Atomic step `i` is assigned
`tid := some (i + 1)` (distinct from user `tid = 0` and from every other atomic step `j ≠ i`). -/
def stepBaseEv (stepNum : Nat) : (st : HwRunStep) → st.evType → Event
  | .cycle tr, ⟨e, _⟩ =>
      if (tr.base.ev e).isR then { tr.base.ev e with val := tr.obs e } else tr.base.ev e
  | .atomic _ ws, k =>
      { kind := .write, isInit := false, tid := some (stepNum + 1), loc := some ws[k].1,
        size := 1, val := ws[k].2.zeroExtend 64 }

/-- Architectural event metadata for each event in `RunEv R`, with observed read values on user
cycle reads and `tid = some (i.val + 1)` on external atomic writes of step `i`. -/
def runBaseEv (R : HwRunTrace) : RunEv R → Event
  | .init a =>
      { kind := .write, isInit := true, tid := none, loc := some a, size := 1,
        val := (R.init a).zeroExtend 64 }
  | .step i e => stepBaseEv i.val R.steps[i] e

/-- Intra-step `po` on a single `HwRunStep`. -/
def stepPo : (st : HwRunStep) → st.evType → st.evType → Prop
  | .cycle tr, ⟨e1, _⟩, ⟨e2, _⟩ => tr.base.po e1 e2
  | .atomic _ _, k1, k2 => k1.val < k2.val

/-- Program order `po` on `RunEv R`: within-cycle `po`, cross-cycle user order (`i1 < i2`),
and within-atomic-step write order (`k1 < k2`). No `po` between distinct agents or distinct
atomic steps. -/
def runPo (R : HwRunTrace) : Rel (RunEv R)
  | .step i1 e1, .step i2 e2 =>
      if heq : i1 = i2 then
        stepPo R.steps[i1] e1 (heq ▸ e2)
      else
        match R.steps[i1], R.steps[i2] with
        | .cycle _, .cycle _ => i1.val < i2.val
        | _, _ => False
  | _, _ => False

/-- Intra-step lift of a per-cycle relation (`rmw`, `amo`, `lxsx`, `sm`, `iico*`). -/
def stepCycleRel (rel : ∀ tr : HwTrace, Rel tr.carrier) :
    (st : HwRunStep) → st.evType → st.evType → Prop
  | .cycle tr, ⟨e1, _⟩, ⟨e2, _⟩ => rel tr e1 e2
  | .atomic _ _, _, _ => False

/-- Lift a per-cycle relation (`rmw`, `amo`, `lxsx`, `sm`, `iico*`) to `RunEv R`. -/
def liftCycleRel (R : HwRunTrace) (rel : ∀ tr : HwTrace, Rel tr.carrier) : Rel (RunEv R)
  | .step i1 e1, .step i2 e2 =>
      if heq : i1 = i2 then stepCycleRel rel R.steps[i1] e1 (heq ▸ e2) else False
  | _, _ => False

/-- Multi-agent realization of a run `R` under variant `v` (Option B):
    fixes event metadata (`runBaseEv R`), `po` (`runPo R`), and intra-cycle relations; leaves
    BOTH `rf` (total on reads, value-matching) and `co` (well-formed, init-minimal) existential. -/
def RealizesRunV2 (v : Variant) (R : HwRunTrace) (ex : CandidateExec (RunEv R)) : Prop :=
  ex.ev = runBaseEv R ∧
  ex.po = runPo R ∧
  ex.rmw = liftCycleRel R (fun tr => tr.base.rmw) ∧
  ex.amo = liftCycleRel R (fun tr => tr.base.amo) ∧
  ex.lxsx = liftCycleRel R (fun tr => tr.base.lxsx) ∧
  ex.sm = liftCycleRel R (fun tr => tr.base.sm) ∧
  ex.iicoData = liftCycleRel R (fun tr => tr.base.iicoData) ∧
  ex.iicoCtrl = liftCycleRel R (fun tr => tr.base.iicoCtrl) ∧
  ex.iicoOrder = liftCycleRel R (fun tr => tr.base.iicoOrder) ∧
  (∀ w r, ex.rf w r → (ex.ev w).val = (ex.ev r).val) ∧
  (∀ r, ex.R r → ∃ w, ex.rf w r) ∧
  (∀ a b, ex.co a b → (ex.ev b).tid.isSome = true) ∧
  ex.WellFormed v

/-- Multi-agent run-level C2 conformance (Option B, named premise): every executed run `R` has a
`Cat.Consistent` multi-agent realizing execution `ex`. -/
def ConformsRunV2 (C : ChipMemConfig) (ExecutesRun : HwRunTrace → Prop) : Prop :=
  ∀ R : HwRunTrace, ExecutesRun R →
    ∃ ex : CandidateExec (RunEv R),
      RealizesRunV2 C.variant R ex ∧ Cat.Consistent C.variant ex

/-- Step-boundary order involving external atomic writes: `e1` precedes `e2` whenever
`step(e1) < step(e2)` and at least one of `e1, e2` is an external atomic write. -/
def boundaryOrder (R : HwRunTrace) : Rel (RunEv R)
  | .step i1 e1, .step i2 e2 =>
      i1.val < i2.val ∧
        (RunEv.isAtomic (.step i1 e1) = true ∨ RunEv.isAtomic (.step i2 e2) = true)
  | _, _ => False

/-- Ordering-only boundary premise (Option B): `Cat.ob v ex` is acyclic together with
`boundaryOrder R` (no hardware `ob` cycle contradicts placing external atomic writes at their
step boundaries). Satisfiable on runs with unrelated-address steps.

Scope note (reviewer-2 MED-3): `Cat.ob` constrains `Exp` (and `Tag`) communication only;
implicit translation-walk reads (`Imp`) are not in `expObs`, so `BlocksAtBoundaries` does not
constrain page-walk reads against env descriptor writes (e.g. hardware or kernel AF/PTE updates).
Those are handled separately by `Side` / B7. -/
def BlocksAtBoundaries (v : Variant) (R : HwRunTrace) (ex : CandidateExec (RunEv R)) : Prop :=
  Irreflexive (rPlus (rUnion (Cat.ob v ex) (boundaryOrder R)))

/-- Multi-agent run-level C2 conformance with boundary ordering (Option B, named premise):
every executed run `R` has a `Cat.Consistent` multi-agent realizing execution `ex` satisfying
`BlocksAtBoundaries`. Stated existentially over `ex` (the real hardware execution), not `∀ ex`,
because `RealizesRunV2` constrains `rf` only up to value (`rf_val`) and a spurious `ex` on an
ABA run with recurring byte values can fail `BlocksAtBoundaries`. -/
def ConformsRunV2B (C : ChipMemConfig) (ExecutesRun : HwRunTrace → Prop) : Prop :=
  ∀ R : HwRunTrace, ExecutesRun R →
    ∃ ex : CandidateExec (RunEv R),
      RealizesRunV2 C.variant R ex ∧ Cat.Consistent C.variant ex ∧
        BlocksAtBoundaries C.variant R ex

end
end CertiFFI.Card.Rules.Std.MemModel.Conformance
