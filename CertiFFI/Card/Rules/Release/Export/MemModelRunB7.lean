/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelRunB

/-!
# Release Export: Option B Stage 2 (B7) — vvar Seqlock Carve-Out & Windowed Flag-Only Env Writes

Composes `Interface/RunB7` + `Bridge/ObsChainOutside` into the Release-level consumer theorem:
* `SeqRunMemBOutside`: every cycle step `i` OUTSIDE `inSec` starts from `memAt R i` and logs
  `x.log`, and every atomic step satisfies `StepOK`. Cycles inside `inSec` (anchored by the
  deployment ledger to the pinned vDSO seqlock read sections via `VdsoAnchor.inSection`) are
  covered by the named pass-level premise `SeqlockPassEquiv`.
* `seqAArch64_memory_of_run_B_outside`: discharges `O-RunChain` outside `inSec` FROM
  `ConformsRunV2BOutside` + `SeqlockReadOnly` (with `SideAt` and `OSAtomicObligation` explicit).
* `envDescFlagsOnly_step_memFlagsOnlyAt`: re-exports the window-scoped `EnvDescFlagsOnly`
  preservation lemma (`MemFlagsOnlyAt` preserved across `.env` descriptor steps inside `inWindow`).
-/

open IsaWitness.Std.MemModel.Bridge (MemFlagsOnlyAt memFlagsOnlyAt_envStep_of_envDescFlagsOnly memFn_replayWrites_atomicLog)
open IsaWitness.Release.Export.MemModelRunB (SailRunB SailStepB atomicAgentToBridge)
open IsaWitness.Release.Export.MemModelRunB.SailStepB (atomic cycle)
namespace CertiFFI.Card.Rules.Release.Export.MemModelRunB7
open CertiFFI.Card.Rules.Std.MemModel
open Sail
open IsaWitness.Std.MemModel
open IsaWitness.Std.MemModel.Bridge CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open CertiFFI.Card.Rules.Release.Export.MemModelRunB
set_option autoImplicit false
@[expose] public section

/-- Sequential run-level memory semantics outside carved-out seqlock read sections `inSec`:
* every cycle step `i` with `¬ inSec R.toIface i` starts from `memAt R.toBridge i` (ending with
  `memAt R.toBridge (i + 1)`) and logs `x.log`;
* every atomic step updates `memAt` via `applyWrites` and satisfies `StepOK R.toIface i`.

Note (reviewer-2): `SeqRunMemBOutside` concludes NOTHING about cycles inside `inSec`; their
correctness rests on `Conformance.SeqlockPassEquiv`, a separate named premise that
`seqAArch64_memory_of_run_B_outside` does not take (so the ledger must list both
`ConformsRunV2BOutside` and `SeqlockPassEquiv`). Likewise, `SideAt` for `¬ inSec` cycles remains
an input hypothesis here (`SideFlagsOnly` / `envDescFlagsOnly_step_memFlagsOnlyAt` do not yet
discharge `SideAt`; discharging walk AF/DBM invariance on `__TopLevel` is deferred to B7c). -/
def SeqRunMemBOutside {real : Type} [Sail.SailReal real]
    (inSec : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop) (R : SailRunB) : Prop :=
  ∀ (i : Nat) (st : SailStepB), R.steps[i]? = some st →
    match st with
    | .cycle x s0 m' =>
        ¬ inSec R.toIface i →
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

/-- **Option B Stage 2 (B7b) Release consumer theorem**: discharges `O-RunChain` for every cycle
outside the carved-out vDSO seqlock read sections `inSec` FROM `ConformsRunV2BOutside` +
`SeqlockReadOnly` (no `RunChainObligation` hypothesis). Cycles inside `inSec` are covered by the
named pass-level premise `Conformance.SeqlockPassEquiv`.

Known defect: `ConformsRunV2BOutside` orders every step of the kernel with the steps of all threads outside
the sections `inSec`, also for memory that the kernel doesn't touch. As we read its manual, Arm doesn't
promise that. Besides, in our model each piece of a store is written exactly once; Arm allows a store made of
several pieces to run again. On a real chip the assumption can therefore be false, and then this theorem says
nothing. See "Known defect" in the newest `docs/TRUST-BASE.md` of IsaWitness. -/
theorem seqAArch64_memory_of_run_B_outside {real : Type} [Sail.SailReal real]
    (C : ChipMemConfig)
    (inSec : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (ExecutesRun : SailRunB → Prop)
    (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (hC2B : Conformance.ConformsRunV2BOutside C inSec (RunOfB ExecutesRun))
    (hro : ∀ R, ExecutesRun R → Conformance.SeqlockReadOnly (inSec R.toIface) R.toIface)
    (hlog : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      newEvents {s0 with mem := m'}
        (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) = x.log)
    (hobs : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      (Thread.bytesOfLog Thread.armCls x.log m' 0 0).map rv = obsList x)
    (hside : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      ¬ inSec R.toIface i →
      SideAt R i x m')
    (hcov : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (IsaWitness.Release.Export.MemModelRunB.SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.InRange e)
    (hos : IsaWitness.Std.MemModel.Conformance.OSAtomicObligation (RunOfB ExecutesRun) StepOK) :
    ∀ R, ExecutesRun R → SeqRunMemBOutside (real := real) inSec StepOK R := by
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
    intro hnoti
    have hstB : R.toBridge.steps[i]? = some (.cycle x) := by
      simp [IsaWitness.Release.Export.MemModelRunB.SailRunB.toBridge, hst, IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge]
    exact run_userCycleSCRun_at_memAt_outside (ArmFull.Functions.__TopLevel (real := real) ())
      (topLevel_readLogged ()) C inSec (RunOfB ExecutesRun) hC2B R.toBridge hRb (hro R hR)
      hcovB hrangeB i x hstB hnoti s0 m' (hlog R hR i x s0 m' hst) (hobs R hR i x s0 m' hst)
      (hside R hR i x s0 m' hst hnoti)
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

/-- Release re-export of the window-scoped `EnvDescFlagsOnly` preservation lemma: inside
`inWindow i`, an atomic `.env` step targeting `descAddrs` preserves `MemFlagsOnlyAt descAddrs`. -/
theorem envDescFlagsOnly_step_memFlagsOnlyAt {R : SailRunB}
    {endMem : Conformance.HwTrace → Addr → BitVec 8}
    {inWindow : Nat → Prop} {descAddrs : Nat → Prop}
    {i : Nat} {ws : List (Addr × BitVec 8)}
    (hwin : inWindow i)
    (hst : R.steps[i]? = some (.atomic .env ws))
    (henv : IsaWitness.Std.MemModel.Conformance.EnvDescFlagsOnly endMem inWindow (fun a => descAddrs a.toNat) R.toIface)
    (hmemEq : IsaWitness.Std.MemModel.Conformance.memAt endMem R.toIface i = Thread.memFn (IsaWitness.Std.MemModel.Bridge.memAt R.toBridge i))
    (honly : ∀ p ∈ ws, descAddrs p.1.toNat)
    {m1 : Mem} (hm : MemFlagsOnlyAt descAddrs m1 (IsaWitness.Std.MemModel.Bridge.memAt R.toBridge i)) :
    MemFlagsOnlyAt descAddrs m1 (IsaWitness.Std.MemModel.Bridge.memAt R.toBridge (i + 1)) := by
  have hstB : R.toBridge.steps[i]? = some (.atomic .env ws) := by
    simp [IsaWitness.Release.Export.MemModelRunB.SailRunB.toBridge, hst, IsaWitness.Release.Export.MemModelRunB.SailStepB.toBridge, atomicAgentToBridge]
  exact memFlagsOnlyAt_envStep_of_envDescFlagsOnly hwin hstB henv hmemEq honly hm

end
end CertiFFI.Card.Rules.Release.Export.MemModelRunB7
