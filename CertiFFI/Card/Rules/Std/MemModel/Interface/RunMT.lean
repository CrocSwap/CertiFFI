/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Run

/-!
# Thin Foundational Interface for N-Thread Runs (Lane CO, stage C1)

Definitions ONLY (zero proofs, zero tactics, chip-agnostic per D1629; Rule 7).

Generalises the Option B run carrier (`Interface/Run.lean`) from ONE user thread plus atomic
OS/environment agents to N user threads sharing one candidate execution:

* `HwRunTraceMT` pairs a run `run : HwRunTrace` (the same step list and the same event carrier
  `RunEv run`, so every B1-B6 carrier lemma applies unchanged) with `thr : Nat → Nat`, the user
  thread that executed each cycle step (read only on cycle steps; atomic steps ignore it).
  `thr` is evidence (which hardware thread ran the cycle), not derived state.
* Agent ids (`RunEv.agentTid`): user thread `t` gets `tid := some (2 * t)`; atomic step `i` gets
  `tid := some (2 * i + 1)` (one agent per atomic step, as in Option B). Initial writes keep
  `tid := none`. Hence events of distinct user threads are external (`ext`), so cross-thread
  `rf`/`co`/`fr` between explicit accesses lie in `Cat.obs ⊆ Cat.ob`.
* `runPoMT`: intra-step `po`, plus cross-cycle order (`i1 < i2`) only between cycles of the SAME
  user thread. No `po` between distinct threads or atomic steps.
* `RealizesRunMT` / `ConformsRunMT`: N-thread realisation (same guards as `RealizesRunV2`: `rf`
  and `co` both existential) and the weak-memory C2 premise (`Cat.Consistent` only).
* `boundaryOrderMT` / `BlocksAtBoundariesMT` / `ConformsRunMTB`: step-boundary order between
  events of DISTINCT agents; for N = 1 this is exactly Option B's `boundaryOrder`.
* `CrossAgentForward`: the ordering fact the per-thread trace bridge actually consumes
  (cross-agent `rf`/`co`/`fr` go forward in step order). It is implied by
  `BlocksAtBoundariesMT` (stage C1) and, for an hb-compatible step order, by data-race freedom
  (stage C3), so the obs-chain proof is stated once over it.
-/

open IsaWitness.Std.MemModel.Conformance (HwRunTrace)
namespace CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- An N-thread run: the Option B step list plus the user thread of each cycle step. -/
structure HwRunTraceMT where
  run : HwRunTrace
  /-- User thread that executed cycle step `i` (ignored on atomic steps). -/
  thr : Nat → Nat

/-- Agent id of an event of an N-thread run: `some (2 * t)` for a cycle event of user thread
`t`, `some (2 * i + 1)` for a write of atomic step `i`, `none` for an initial write. -/
def RunEv.agentTid {R : HwRunTrace} (thr : Nat → Nat) : RunEv R → Option Nat
  | .init _ => none
  | .step i _ =>
      match R.steps[i] with
      | .cycle _ => some (2 * thr i.val)
      | .atomic _ _ => some (2 * i.val + 1)

/-- Event metadata of an N-thread run: Option B metadata (`runBaseEv`, observed read values,
size-1 atomic writes) with the thread id replaced by the agent id `RunEv.agentTid thr`. -/
def runBaseEvMT (R : HwRunTrace) (thr : Nat → Nat) (e : RunEv R) : Event :=
  { runBaseEv R e with tid := RunEv.agentTid thr e }

/-- Program order of an N-thread run: intra-step `po`, and cross-cycle order `i1 < i2` between
cycles of the same user thread. No `po` between distinct threads or atomic steps. -/
def runPoMT (R : HwRunTrace) (thr : Nat → Nat) : Rel (RunEv R)
  | .step i1 e1, .step i2 e2 =>
      if heq : i1 = i2 then
        stepPo R.steps[i1] e1 (heq ▸ e2)
      else
        match R.steps[i1], R.steps[i2] with
        | .cycle _, .cycle _ => i1.val < i2.val ∧ thr i1.val = thr i2.val
        | _, _ => False
  | _, _ => False

/-- N-thread realisation of a run under variant `v`: fixes event metadata (`runBaseEvMT`), `po`
(`runPoMT`) and the intra-cycle relations; leaves BOTH `rf` (total on reads, value-matching)
and `co` (well-formed, init-minimal) existential, exactly as `RealizesRunV2`. -/
def RealizesRunMT (v : Variant) (R : HwRunTrace) (thr : Nat → Nat)
    (ex : CandidateExec (RunEv R)) : Prop :=
  ex.ev = runBaseEvMT R thr ∧
  ex.po = runPoMT R thr ∧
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

/-- N-thread weak-memory C2 conformance (named premise): every executed N-thread run has a
`Cat.Consistent` realising execution. No ordering between threads is assumed. -/
def ConformsRunMT (C : ChipMemConfig) (ExecutesRunMT : HwRunTraceMT → Prop) : Prop :=
  ∀ R : HwRunTraceMT, ExecutesRunMT R →
    ∃ ex : CandidateExec (RunEv R.run),
      RealizesRunMT C.variant R.run R.thr ex ∧ Cat.Consistent C.variant ex

/-- Step-boundary order between events of distinct agents (distinct user threads, or an atomic
step and anything else): `e1` precedes `e2` whenever `step(e1) < step(e2)`. -/
def boundaryOrderMT (R : HwRunTrace) (thr : Nat → Nat) : Rel (RunEv R)
  | .step i1 e1, .step i2 e2 =>
      i1.val < i2.val ∧ RunEv.agentTid thr (.step i1 e1) ≠ RunEv.agentTid thr (.step i2 e2)
  | _, _ => False

/-- Instruction-granularity interleaving premise for N threads: `Cat.ob` is acyclic together with
the cross-agent step-boundary order (the run's step order is a coarse interleaving that no
hardware `ob` cycle contradicts).

NOT a weak-memory premise (burn-5 r1 H1): it orders the cycles of distinct USER threads too, so
it forbids every non-SC outcome between user threads (e.g. SB, which GB10 shows). Kept for the
SC-interleaving reading only; the weak premise is `BlocksAtAtomicMT` (atomic steps only) with
data-race freedom of the user threads (`ConformsRunMTA` and its consumers). -/
def BlocksAtBoundariesMT (v : Variant) (R : HwRunTrace) (thr : Nat → Nat)
    (ex : CandidateExec (RunEv R)) : Prop :=
  Irreflexive (rPlus (rUnion (Cat.ob v ex) (boundaryOrderMT R thr)))

/-- N-thread C2 conformance with boundary ordering (named premise; existential over the
hardware execution `ex`, as `ConformsRunV2B`). -/
def ConformsRunMTB (C : ChipMemConfig) (ExecutesRunMT : HwRunTraceMT → Prop) : Prop :=
  ∀ R : HwRunTraceMT, ExecutesRunMT R →
    ∃ ex : CandidateExec (RunEv R.run),
      RealizesRunMT C.variant R.run R.thr ex ∧ Cat.Consistent C.variant ex ∧
        BlocksAtBoundariesMT C.variant R.run R.thr ex

/-- An event of a cycle step, i.e. a user-thread event (not an initial write, not an atomic
OS/environment step's write). -/
def RunEv.IsUser {R : HwRunTrace} : RunEv R → Prop
  | .init _ => False
  | .step i _ =>
      match R.steps[i] with
      | .cycle _ => True
      | .atomic _ _ => False

/-- Step-boundary order restricted to pairs with an atomic (OS/environment) step on at least one
side: `e1` precedes `e2` whenever `step(e1) < step(e2)` and one of them is not a user event.
Cycles of distinct user threads are NOT ordered. -/
def atomicBoundaryOrderMT (R : HwRunTrace) : Rel (RunEv R)
  | .step i1 e1, .step i2 e2 =>
      i1.val < i2.val ∧ (¬ RunEv.IsUser (.step i1 e1) ∨ ¬ RunEv.IsUser (.step i2 e2))
  | _, _ => False

/-- Atomic-step boundary premise: `Cat.ob` is acyclic together with the step order between each
atomic OS/environment step and every other step. User threads are not ordered with each other,
so weak outcomes between user threads (SB, MP without barriers, IRIW) are not excluded.

What it assumes (burn-5 r2 N1): every other thread's accesses to the bytes an atomic step
writes are ordered consistently with the step order. The Option B justification (the issuing
thread is blocked in the syscall) covers only the ISSUING thread; for N ≥ 2 the premise FAILS
for a racy concurrent observer, e.g. a thread that reads a byte of a syscall buffer at a later
step and still sees the old value (`fr` back plus the boundary edge is a cycle). Consumers must
choose the atomic-step granularity accordingly: for the vDSO seqlock, one atomic step per
kernel store (seq-odd, each data store, seq-even), never one step for the whole update, or the
premise would exclude exactly the mid-update observations the seqlock tolerates. -/
def BlocksAtAtomicMT (v : Variant) (R : HwRunTrace) (ex : CandidateExec (RunEv R)) : Prop :=
  Irreflexive (rPlus (rUnion (Cat.ob v ex) (atomicBoundaryOrderMT R)))

/-- N-thread C2 conformance with the atomic-step boundary premise only (existential over the
hardware execution `ex`). -/
def ConformsRunMTA (C : ChipMemConfig) (ExecutesRunMT : HwRunTraceMT → Prop) : Prop :=
  ∀ R : HwRunTraceMT, ExecutesRunMT R →
    ∃ ex : CandidateExec (RunEv R.run),
      RealizesRunMT C.variant R.run R.thr ex ∧ Cat.Consistent C.variant ex ∧
        BlocksAtAtomicMT C.variant R.run ex

/-- A relation on step events goes forward in step order across distinct steps. -/
def StepForward (R : HwRunTrace) (rel : Rel (RunEv R)) : Prop :=
  ∀ (i j : Fin R.steps.length) (a : (R.steps[i]).evType) (b : (R.steps[j]).evType),
    rel (.step i a) (.step j b) → i ≠ j → i.val < j.val

/-- Cross-agent communication goes forward in step order: every `rf`, `co` or `fr` edge between
step events of distinct agents runs from an earlier step to a later one. This is the only
cross-agent fact the per-thread trace bridge consumes. -/
def CrossAgentForward (R : HwRunTrace) (thr : Nat → Nat) (ex : CandidateExec (RunEv R)) : Prop :=
  StepForward R (fun a b =>
    RunEv.agentTid thr a ≠ RunEv.agentTid thr b ∧ (ex.rf a b ∨ ex.co a b ∨ ex.fr a b))

end
end CertiFFI.Card.Rules.Std.MemModel.Conformance
