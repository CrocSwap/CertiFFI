/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelRunB
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.Export.Concurrency
open IsaWitness.Std.MemModel.Bridge (crossAgentForward_of_blocks memFn_replayWrites_atomicLog run_userCycleSCRun_at_memAt_MT)
open IsaWitness.Release.Export.MemModelRunB (SailRunB atomicAgentToBridge)
open IsaWitness.Release.Export.MemModelRunB.SailStepB (atomic cycle)
public section
/-!
# Release Export: N-thread run-level memory consumer (Lane CO, stage C1)

Generalises Option B's B6 consumer (`MemModelRunB.seqAArch64_memory_of_run_B`) from one user
thread to N user threads sharing one candidate execution. A run is a `SailRunB` plus the user
thread `thr i` of each cycle step; the conclusion is Option B's `SeqRunMemB` unchanged (every
cycle of every thread runs Sail's `__TopLevel` from the chained sequential memory `memAt`).

* `seqRunMemB_of_crossAgentForward`: the generic form, from ANY family of realising executions
  that are `Cat.Consistent` and satisfy `CrossAgentForward` (stage C3 supplies one from data-race
  freedom and an hb-compatible step order).
* `seqAArch64_memory_of_run_MT`: from the N-thread boundary premise `ConformsRunMTB` (an
  SC-interleaving premise, not weak memory; see `MemModelConcurrency` for the weak claim).
* `ThreadRegContinuity`: the named per-thread register-continuity obligation.

Trust accounting as in B6: `SideAt` (walk-read agreement) and `OSAtomicObligation` stay explicit;
`O-RunChain` for explicit accesses is discharged from the named N-thread premise.
-/

namespace CertiFFI.Card.Rules.Release.Export.MemModelRunMT
open CertiFFI.Card.Rules.Std.MemModel
set_option autoImplicit false
open IsaWitness.Std.MemModel
open IsaWitness.Std.MemModel.Bridge CertiFFI.Card.Rules.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export.MemModelRunB

/-- Executed N-thread generic runs of an executed-run predicate over (`SailRunB`, thread map). -/
@[expose] def RunOfMT (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (R' : IsaWitness.Std.MemModel.Conformance.HwRunTraceMT) : Prop :=
  ∃ R thr, ExecutesRun R thr ∧ R' = ⟨R.toIface, thr⟩

/-- Executed generic runs (threads forgotten), for the OS/environment atomicity obligation. -/
@[expose] def RunOfMTRun (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (R' : IsaWitness.Std.MemModel.Conformance.HwRunTrace) : Prop :=
  ∃ R thr, ExecutesRun R thr ∧ R' = R.toIface

/-- **Generic N-thread consumer**: any `Cat.Consistent` N-thread realisation satisfying
`CrossAgentForward` gives `SeqRunMemB` for every executed run. -/
theorem seqRunMemB_of_crossAgentForward {real : Type} [Sail.SailReal real] (v : Variant)
    (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (hex : ∀ R thr, ExecutesRun R thr →
      ∃ ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toBridge.toIface),
        IsaWitness.Std.MemModel.Conformance.RealizesRunMT v R.toBridge.toIface thr ex ∧ Cat.Consistent v ex ∧
          IsaWitness.Std.MemModel.Conformance.CrossAgentForward R.toBridge.toIface thr ex)
    (hlog : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      newEvents {s0 with mem := m'}
        (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) = x.log)
    (hobs : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      (Thread.bytesOfLog Thread.armCls x.log m' 0 0).map rv = obsList x)
    (hside : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') → SideAt R i x m')
    (hcov : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') → ∀ e ∈ x.log, Thread.InRange e)
    (hos : IsaWitness.Std.MemModel.Conformance.OSAtomicObligation (RunOfMTRun ExecutesRun) StepOK) :
    ∀ R thr, ExecutesRun R thr → SeqRunMemB (real := real) StepOK R := by
  intro R thr hR i st hst
  obtain ⟨ex, hr, hc, hfwd⟩ := hex R thr hR
  have hcovB : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.toBridge.steps →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e := by
    intro x hx
    rcases List.mem_map.1 hx with ⟨st', hst', heq⟩
    cases st' with
    | atomic _ _ => simp [IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge] at heq
    | cycle x' s0' m'' =>
      simp only [IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge, IsaWitness.Std.MemModel.Bridge.RunStep.cycle.injEq] at heq
      subst heq
      rcases List.getElem_of_mem hst' with ⟨j, hj, hget⟩
      have hget? : R.steps[j]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x' s0' m'') := by
        rw [List.getElem?_eq_getElem hj, hget]
      exact hcov R thr hR j x' s0' m'' hget?
  have hrangeB : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.toBridge.steps →
      ∀ e ∈ x.log, Thread.InRange e := by
    intro x hx
    rcases List.mem_map.1 hx with ⟨st', hst', heq⟩
    cases st' with
    | atomic _ _ => simp [IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge] at heq
    | cycle x' s0' m'' =>
      simp only [IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge, IsaWitness.Std.MemModel.Bridge.RunStep.cycle.injEq] at heq
      subst heq
      rcases List.getElem_of_mem hst' with ⟨j, hj, hget⟩
      have hget? : R.steps[j]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x' s0' m'') := by
        rw [List.getElem?_eq_getElem hj, hget]
      exact hrange R thr hR j x' s0' m'' hget?
  cases st with
  | cycle x s0 m' =>
    have hstB : R.toBridge.steps[i]? = some (.cycle x) := by
      simp [IsaWitness.Release.Export.MemModelRunB.SailRunB.toBridge, hst, IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge]
    exact run_userCycleSCRun_at_memAt_MT (ArmFull.Functions.__TopLevel (real := real) ())
      (topLevel_readLogged ()) R.toBridge ex hr hc hfwd hcovB hrangeB i x hstB s0 m'
      (hlog R thr hR i x s0 m' hst) (hobs R thr hR i x s0 m' hst) (hside R thr hR i x s0 m' hst)
  | atomic who ws =>
    have hstB : R.toBridge.steps[i]? = some (.atomic (atomicAgentToBridge who) ws) := by
      simp [IsaWitness.Release.Export.MemModelRunB.SailRunB.toBridge, hst, IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge]
    have hwho : (atomicAgentToBridge who).toIface = who := by cases who <;> rfl
    have hstepI : R.toIface.steps[i]? = some (.atomic who ws) := by
      simp [IsaWitness.Release.Export.MemModelRunB.SailRunB.toIface, IsaWitness.Std.MemModel.Bridge.RunTrace.toIface, IsaWitness.Release.Export.MemModelRunB.SailRunB.toBridge, hst, IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge,
        IsaWitness.Std.MemModel.Bridge.RunStep.toIface, hwho]
    refine ⟨?_, hos _ ⟨R, thr, hR, rfl⟩ i who ws hstepI⟩
    rw [IsaWitness.Std.MemModel.Bridge.memAt_succ R.toBridge i _ hstB]
    exact memFn_replayWrites_atomicLog ws (IsaWitness.Std.MemModel.Bridge.memAt R.toBridge i)

/-- `j` is the next cycle step of user thread `thr i` after cycle step `i`. -/
@[expose] def NextThreadCycle (R : SailRunB) (thr : Nat → Nat) (i j : Nat) : Prop :=
  i < j ∧ thr j = thr i ∧
    ∀ k, i < k → k < j → ∀ y s m, R.steps[k]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle y s m) → thr k ≠ thr i

/-- **Named obligation (burn-5 r1 H5, r2 N2)**: per-thread register continuity. `caller k` is
the user thread on whose behalf atomic step `k` runs (`none` for an environment step). When `j`
is the next cycle of `i`'s thread and no atomic step on behalf of that thread lies between
them, cycle `j` starts from the registers cycle `i` ended with. Environment steps and other
threads' syscalls in between do not switch the obligation off. `SeqRunMemB` does not imply
this (it leaves each cycle's `s0` free); an `ExecutesRun` predicate must carry it for a
per-thread reading of the consumers. Across the thread's own syscall its registers change by
the OS contract (stage C4, out of scope without Doug), so that case is excluded. -/
@[expose] def ThreadRegContinuity {real : Type} [Sail.SailReal real] (R : SailRunB)
    (thr : Nat → Nat) (caller : Nat → Option Nat) : Prop :=
  ∀ i j x s0 m' y s1 m'',
    R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
    R.steps[j]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle y s1 m'') →
    NextThreadCycle R thr i j →
    (∀ k, i < k → k < j → ∀ a ws, R.steps[k]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.atomic a ws) →
      caller k ≠ some (thr i)) →
    s1.regs = (finSt (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'})).regs

/-- **C1.3 N-thread Release consumer, SC-interleaving premise**: from the N-thread boundary
premise `ConformsRunMTB` (the run's step order is an instruction-granularity interleaving that no
hardware `ob` cycle contradicts), every cycle of every user thread runs Sail's `__TopLevel` from
the chained sequential memory.

NOT a weak-memory result (burn-5 r1 H1): `BlocksAtBoundariesMT` orders cycles of distinct user
threads, so it forbids every non-SC user-thread outcome (SB, which GB10 shows). The weak-memory
claim is `MemModelConcurrency.seqAArch64_memory_of_run_weak`.

Known defect: `ConformsRunMTB` orders every step of the kernel with the steps of all threads, also for memory
that the kernel doesn't touch. As we read its manual, Arm doesn't promise that. Besides, in our model each
piece of a store is written exactly once; Arm allows a store made of several pieces to run again. On a real
chip the assumption can therefore be false, and then this theorem says nothing. See "Known defect" in the
newest `docs/TRUST-BASE.md` of IsaWitness. -/
theorem seqAArch64_memory_of_run_MT {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (hC2 : IsaWitness.Std.MemModel.Conformance.ConformsRunMTB C (RunOfMT ExecutesRun))
    (hlog : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      newEvents {s0 with mem := m'}
        (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) = x.log)
    (hobs : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      (Thread.bytesOfLog Thread.armCls x.log m' 0 0).map rv = obsList x)
    (hside : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') → SideAt R i x m')
    (hcov : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') → ∀ e ∈ x.log, Thread.InRange e)
    (hos : IsaWitness.Std.MemModel.Conformance.OSAtomicObligation (RunOfMTRun ExecutesRun) StepOK) :
    ∀ R thr, ExecutesRun R thr → SeqRunMemB (real := real) StepOK R := by
  refine seqRunMemB_of_crossAgentForward C.variant ExecutesRun StepOK ?_ hlog hobs hside hcov
    hrange hos
  intro R thr hR
  obtain ⟨ex, hr, hc, hbb⟩ := hC2 ⟨R.toIface, thr⟩ ⟨R, thr, hR, rfl⟩
  exact ⟨ex, hr, hc, crossAgentForward_of_blocks hr hbb⟩

end CertiFFI.Card.Rules.Release.Export.MemModelRunMT
