/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelRunB
public import IsaWitness.Std.MemModel.Bridge.Export.Core
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.Export.Exec
open IsaWitness.Std.MemModel.Bridge (memFn_replayWrites_atomicLog run_userCycleSCRun_at_memAt)
open IsaWitness.Release.Export.MemModelRunB (SailRunB SailStepB atomicAgentToBridge)
open IsaWitness.Release.Export.MemModelRunB.SailStepB (atomic cycle)
public section
/-!
# Option B (B6): Run-level memory-model consumer with `O-RunChain` discharged for explicit accesses

Replaces the restated `hchain : Conformance.RunChainObligation` premise of Option A
(`Release.Export.MemModelRun.seqAArch64_memory_of_run`) with the Option B multi-agent run-level
conformance premise `Conformance.ConformsRunV2B` (named premise: multi-agent `RealizesRunV2` +
`Cat.Consistent` + `BlocksAtBoundaries` for the same execution `ex`).

Trust accounting (reviewer-2 MED-2 / B5 MED):
* `O-RunChain` for explicit accesses is **discharged FROM `ConformsRunV2B` (named premise)** via
  B3–B5 (`LinearizeCarrier`, `LinearizeOb`, `ObsChain`), NOT discharged outright.
* Non-explicit / translation-walk read agreement with the chained memory `memAt R i`
  (`SideAt R i x m'`) remains an explicit input (handled separately by B7 / `Side`).
* `O-OSAtomic` (`Conformance.OSAtomicObligation (RunOfB ExecutesRun) StepOK`) remains a named
  premise parameterized by `StepOK` (transported from OSWitness `KernelSteps`/`EnvSteps` in O3).
* Option A (`Release.Export.MemModelRun`) is left intact for backward compatibility.
-/

namespace CertiFFI.Card.Rules.Release.Export.MemModelRunB
open CertiFFI.Card.Rules.Std.MemModel
set_option autoImplicit false
open IsaWitness.Std.MemModel
open IsaWitness.Std.MemModel.Bridge CertiFFI.Card.Rules.Std.MemModel.Bridge

/-- The executed generic runs corresponding to `ExecutesRun`. -/
@[expose] def RunOfB (ExecutesRun : SailRunB → Prop) (R' : IsaWitness.Std.MemModel.Conformance.HwRunTrace) : Prop :=
  ∃ R, ExecutesRun R ∧ R' = R.toIface

/-- Walk-read / non-explicit agreement against the chained sequential memory `Bridge.memAt` at
step `i` (explicitly named remaining input for B7; not covered by `ConformsRunV2B`, which is
`Exp`/`Tag` only). -/
@[expose] def SideAt (R : SailRunB) (i : Nat) (x : HwTrace) (m' : Mem) : Prop :=
  Side Thread.armCls m' (IsaWitness.Std.MemModel.Bridge.memAt R.toBridge i) x.log

/-- Concrete Option B run-level conclusion:
* each cycle `i` runs Sail's `__TopLevel` directly from the chained sequential memory
  `Bridge.memAt R.toBridge i`, matches the hardware run up to memory, ends with
  `Bridge.memAt R.toBridge (i + 1)`, and logs `x.log`;
* each atomic step `i` updates `Thread.memFn (Bridge.memAt …)` by `Conformance.applyWrites`
  and satisfies `StepOK R.toIface i`. -/
@[expose] def SeqRunMemB {real : Type} [Sail.SailReal real]
    (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop) (R : SailRunB) : Prop :=
  ∀ (i : Nat) (st : SailStepB), R.steps[i]? = some st →
    match st with
    | .cycle x s0 m' =>
        ArmFull.Functions.__TopLevel (real := real) ()
            {s0 with mem := IsaWitness.Std.MemModel.Bridge.memAt R.toBridge i} =
          withMem (IsaWitness.Std.MemModel.Bridge.memAt R.toBridge (i + 1))
            (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) ∧
        newEvents {s0 with mem := IsaWitness.Std.MemModel.Bridge.memAt R.toBridge i}
            (ArmFull.Functions.__TopLevel (real := real) ()
              {s0 with mem := IsaWitness.Std.MemModel.Bridge.memAt R.toBridge i}) = x.log
    | .atomic _ ws =>
        Thread.memFn (IsaWitness.Std.MemModel.Bridge.memAt R.toBridge (i + 1)) =
          IsaWitness.Std.MemModel.Conformance.applyWrites (Thread.memFn (IsaWitness.Std.MemModel.Bridge.memAt R.toBridge i)) ws ∧
        StepOK R.toIface i

/-- **Option B run-level memory-model consumer theorem** (Stage 1 B6):
discharges `O-RunChain` for explicit accesses FROM `ConformsRunV2B` (named premise), with
`SideAt` (walk-read agreement against `memAt`) and `OSAtomicObligation` (`StepOK`) kept explicit.
No `RunChainObligation` hypothesis is taken. -/
theorem seqAArch64_memory_of_run_B {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (ExecutesRun : SailRunB → Prop) (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (hC2B : IsaWitness.Std.MemModel.Conformance.ConformsRunV2B C (RunOfB ExecutesRun))
    (hlog : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      newEvents {s0 with mem := m'}
        (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) = x.log)
    (hobs : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      (Thread.bytesOfLog Thread.armCls x.log m' 0 0).map rv = obsList x)
    (hside : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      SideAt R i x m')
    (hcov : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.InRange e)
    (hos : IsaWitness.Std.MemModel.Conformance.OSAtomicObligation (RunOfB ExecutesRun) StepOK) :
    ∀ R, ExecutesRun R → SeqRunMemB (real := real) StepOK R := by
  intro R hR i st hst
  have hRb : RunOfB ExecutesRun R.toBridge.toIface := ⟨R, hR, rfl⟩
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
      exact hcov R hR j x' s0' m'' hget?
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
      exact hrange R hR j x' s0' m'' hget?
  cases st with
  | cycle x s0 m' =>
    have hstB : R.toBridge.steps[i]? = some (.cycle x) := by
      simp [IsaWitness.Release.Export.MemModelRunB.SailRunB.toBridge, hst, IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge]
    exact run_userCycleSCRun_at_memAt (ArmFull.Functions.__TopLevel (real := real) ())
      (topLevel_readLogged ()) C (RunOfB ExecutesRun) hC2B R.toBridge hRb
      hcovB hrangeB i x hstB s0 m' (hlog R hR i x s0 m' hst) (hobs R hR i x s0 m' hst)
      (hside R hR i x s0 m' hst)
  | atomic who ws =>
    have hstB : R.toBridge.steps[i]? = some (.atomic (atomicAgentToBridge who) ws) := by
      simp [IsaWitness.Release.Export.MemModelRunB.SailRunB.toBridge, hst, IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge]
    have hwho : (atomicAgentToBridge who).toIface = who := by cases who <;> rfl
    have hstepI : R.toIface.steps[i]? = some (.atomic who ws) := by
      simp [IsaWitness.Release.Export.MemModelRunB.SailRunB.toIface, IsaWitness.Std.MemModel.Bridge.RunTrace.toIface, IsaWitness.Release.Export.MemModelRunB.SailRunB.toBridge, hst, IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge,
        IsaWitness.Std.MemModel.Bridge.RunStep.toIface, hwho]
    refine ⟨?_, hos _ ⟨R, hR, rfl⟩ i who ws hstepI⟩
    rw [IsaWitness.Std.MemModel.Bridge.memAt_succ R.toBridge i _ hstB]
    exact memFn_replayWrites_atomicLog ws (IsaWitness.Std.MemModel.Bridge.memAt R.toBridge i)

end CertiFFI.Card.Rules.Release.Export.MemModelRunB
