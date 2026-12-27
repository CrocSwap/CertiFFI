/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelC2
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.Export.Exec
public section
/-!
# The memory-model consumer theorem at run level (D1724, option A)

`seqAArch64_memory_of_run`: for every executed Sail-format run (a list of hardware cycles and
atomic OS/environment steps), every cycle starts from the sequential memory the previous steps
left, ends with that memory updated by the replay of its log (`endMemG_toIface`), and is the Sail
run of `__TopLevel` from the hardware's initial state with that memory (`UserCycleSCRun`: result
and final state up to the memory replay, and the log). Every atomic
step satisfies the OS contract's step relation `StepOK`. This is the concrete `SeqRunMem`; it
replaces the caller-chosen `SeqAArch64Memory` of the per-trace theorems on this path.

Premises:
* C2 (`ConformsTraceV2`) for the run's cycle traces;
* `HwISA` (Doug D1684, with `Side`'s scope) and `Covered`/`InRange` per cycle;
* O-RunChain and O-OSAtomic (`Conformance`, Doug D1724, option A: named, ledgered), at the
  generic start/end memory of a trace (`initMem`: its initial writes; `endMemG`: its co-last
  write per byte).
`SailFormat` is not a premise: the executed cycle traces are those of the executed runs.
Scope: single-agent cycles (`ConformsTraceV2`'s scope); the environment acts only through the
atomic steps.
-/

namespace CertiFFI.Card.Rules.Release.Export.MemModelRun
open CertiFFI.Card.Rules.Std.MemModel
set_option autoImplicit false
open IsaWitness.Std.MemModel
open IsaWitness.Std.MemModel.Bridge CertiFFI.Card.Rules.Std.MemModel.Bridge

/-- The start memory of a trace: the value of its initial write to each byte (0 if none). -/
noncomputable def initMem (tr : Conformance.HwTrace) (a : Addr) : BitVec 8 :=
  open Classical in
  if h : ∃ e, (tr.base.ev e).isInit = true ∧ (tr.base.ev e).loc = some a then
    ((tr.base.ev h.choose).val).truncate 8
  else 0

/-- The end memory of a trace: the value of its `co`-last write to each byte (`initMem` if the
byte has no `co`-maximal write). -/
noncomputable def endMemG (tr : Conformance.HwTrace) (a : Addr) : BitVec 8 :=
  open Classical in
  if h : ∃ w, (tr.base.ev w).isW = true ∧ (tr.base.ev w).loc = some a ∧
      ∀ w', ¬ tr.base.co w w' then
    ((tr.base.ev h.choose).val).truncate 8
  else initMem tr a

theorem initMem_toIface (x : HwTrace) : initMem (toIface x) = Thread.memFn x.mem := by
  funext a
  have hex : ∃ e, ((toIface x).base.ev e).isInit = true ∧
      ((toIface x).base.ev e).loc = some a :=
    ⟨.inr a, by simp [toIface, Thread.toExec, Thread.evOf]⟩
  unfold initMem
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hs := hex.choose_spec
  revert hs
  generalize hex.choose = e
  intro hs
  cases e with
  | inl i => simp [toIface, Thread.toExec, Thread.evOf] at hs
  | inr b =>
    simp only [toIface, Thread.toExec, Thread.evOf, Option.some.injEq] at hs
    obtain ⟨_, rfl⟩ := hs
    simp [toIface, Thread.toExec, Thread.evOf]

/-- **The end memory of a Sail cycle is the replay of its log** (reviewer-2 A1 MED-1/2): the
generic end memory (`co`-last write per byte) of a covered, in-range bridge trace. -/
theorem endMemG_toIface (x : HwTrace) (hcov : ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ e ∈ x.log, Thread.InRange e) :
    endMemG (toIface x) = Thread.memFn (replayWrites x.log x.mem) := by
  funext a
  obtain ⟨w0, hw0, hl0, hm0⟩ := Thread.coMax_exists (bs := x.bs) a
  have hex : ∃ w, ((toIface x).base.ev w).isW = true ∧ ((toIface x).base.ev w).loc = some a ∧
      ∀ w', ¬ (toIface x).base.co w w' :=
    ⟨w0, (Thread.W_iff (Thread.memFn x.mem) w0).2 hw0,
      by cases w0 <;> simp_all [toIface, Thread.toExec, Thread.evOf, Thread.locOf], hm0⟩
  unfold endMemG
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hs := hex.choose_spec
  revert hs
  generalize hex.choose = w
  rintro ⟨hw, hl, hm⟩
  have hw' : Thread.isWr w = true := (Thread.W_iff (Thread.memFn x.mem) w).1 hw
  have hl' : Thread.locOf w = a := by
    cases w <;> simp_all [toIface, Thread.toExec, Thread.evOf, Thread.locOf]
  have hv := Thread.coMax_val (Thread.memFn x.mem) a w hw' hl' hm
  rw [Thread.bReplay_bytesOfLog Thread.armCls x.log x.mem 0 0 hcov hrange] at hv
  rw [← hv]
  cases w with
  | inl i =>
    have hi : x.bs[i.val].isWrite = true := hw'
    simp [toIface, Thread.toExec, Thread.evOf, Thread.evVal, Thread.wVal, hi]
  | inr b => simp [toIface, Thread.toExec, Thread.evOf, Thread.wVal]

/-- The sequential memory after step `i` is computed from the memory before it. -/
theorem memAt_succ (endMem : Conformance.HwTrace → Addr → BitVec 8)
    (R : IsaWitness.Std.MemModel.Conformance.HwRunTrace) (i : Nat) (st : IsaWitness.Std.MemModel.Conformance.HwRunStep)
    (h : R.steps[i]? = some st) :
    IsaWitness.Std.MemModel.Conformance.memAt endMem R (i + 1) =
      IsaWitness.Std.MemModel.Conformance.stepMem endMem (IsaWitness.Std.MemModel.Conformance.memAt endMem R i) st := by
  simp [IsaWitness.Std.MemModel.Conformance.memAt, List.take_add_one, h, List.foldl_append]

/-- One step of a Sail-format run: a hardware cycle (its bridge trace, and the hardware's initial
state and memory for `HwISA`), or an atomic OS/environment step with its byte writes. -/
inductive SailStep where
  | cycle (x : HwTrace) (s0 : IsaWitness.Std.Kit.Closure.St) (m' : Mem)
  | atomic (who : IsaWitness.Std.MemModel.Conformance.AtomicAgent) (writes : List (Addr × BitVec 8))

structure SailRun where
  init : Mem
  steps : List SailStep

def SailStep.toIface : SailStep → IsaWitness.Std.MemModel.Conformance.HwRunStep
  | .cycle x _ _ => .cycle (Bridge.toIface x)
  | .atomic who ws => .atomic who ws

/-- The generic run of a Sail-format run. -/
def SailRun.toIface (R : SailRun) : IsaWitness.Std.MemModel.Conformance.HwRunTrace :=
  ⟨Thread.memFn R.init, R.steps.map SailStep.toIface⟩

/-- The executed cycle traces: those of the cycles of the executed runs. -/
def CycleOf (ExecutesRun : SailRun → Prop) (tr : Conformance.HwTrace) : Prop :=
  ∃ (R : SailRun) (i : Nat) (x : HwTrace) (s0 : IsaWitness.Std.Kit.Closure.St)
    (m' : Mem), ExecutesRun R ∧
    R.steps[i]? = some (SailStep.cycle x s0 m') ∧ tr = toIface x

/-- The executed generic runs. -/
def RunOf (ExecutesRun : SailRun → Prop) (R' : IsaWitness.Std.MemModel.Conformance.HwRunTrace) : Prop :=
  ∃ R, ExecutesRun R ∧ R' = R.toIface

/-- **The concrete run-level conclusion**: each cycle starts from the sequential memory, ends with
it updated by the replay of its log, and is the Sail run of `__TopLevel` from its initial state
with that memory (`UserCycleSCRun`); each atomic step updates the sequential memory by its writes
and satisfies `StepOK`. -/
def SeqRunMem {real : Type} [Sail.SailReal real] (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (R : SailRun) : Prop :=
  ∀ (i : Nat) (st : SailStep), R.steps[i]? = some st →
    match st with
    | .cycle x s0 m' => Thread.memFn x.mem = IsaWitness.Std.MemModel.Conformance.memAt endMemG R.toIface i ∧
        IsaWitness.Std.MemModel.Conformance.memAt endMemG R.toIface (i + 1) = Thread.memFn (replayWrites x.log x.mem) ∧
        UserCycleSCRun (ArmFull.Functions.__TopLevel (real := real) ()) x s0 m'
    | .atomic _ ws => IsaWitness.Std.MemModel.Conformance.memAt endMemG R.toIface (i + 1) =
        IsaWitness.Std.MemModel.Conformance.applyWrites (IsaWitness.Std.MemModel.Conformance.memAt endMemG R.toIface i) ws ∧
        StepOK R.toIface i

/-- **The memory-model consumer theorem at run level** (D1724, option A).
What the conclusion is made of (reviewer-2): in a cycle clause, the start memory
(`memFn x.mem = memAt … i`) is O-RunChain restated, through `initMem_toIface`; nothing proves it.
The end memory (`memAt … (i+1)` = the replay of the log) is proved (`memAt_succ`,
`endMemG_toIface`), and `UserCycleSCRun` is proved per cycle from C2 + `HwISA` via
`b3_userCycleSCRun`. The atomic clause's `StepOK` is O-OSAtomic restated; its memory update is
`memAt_succ`. So the new proved content is the per-cycle Sail run at run scope; the cross-cycle
memory evolution stays named, as option A intends (`docs/memmodel/GB10-C2-LEDGER.md` §5). -/
theorem seqAArch64_memory_of_run {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (ExecutesRun : SailRun → Prop) (StepOK : IsaWitness.Std.MemModel.Conformance.HwRunTrace → Nat → Prop)
    (hC2 : Conformance.ConformsTraceV2 C (CycleOf ExecutesRun))
    (hisa : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStep.cycle x s0 m') →
      HwISA (ArmFull.Functions.__TopLevel (real := real) ()) x s0 m')
    (hcov : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStep.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStep.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.InRange e)
    (hchain : IsaWitness.Std.MemModel.Conformance.RunChainObligation (RunOf ExecutesRun) initMem endMemG)
    (hos : IsaWitness.Std.MemModel.Conformance.OSAtomicObligation (RunOf ExecutesRun) StepOK) :
    ∀ R, ExecutesRun R → SeqRunMem (real := real) StepOK R := by
  intro R hR i st hst
  cases st with
  | cycle x s0 m' =>
    have hx : CycleOf ExecutesRun (toIface x) := ⟨R, i, x, s0, m', hR, hst, rfl⟩
    have hstep : R.toIface.steps[i]? = some (.cycle (toIface x)) := by
      simp [SailRun.toIface, hst, SailStep.toIface]
    refine ⟨?_, ?_, b3_userCycleSCRun C _ hC2 x hx (hcov R hR i x s0 m' hst)
      (hrange R hR i x s0 m' hst) s0 m' (hisa R hR i x s0 m' hst)⟩
    · rw [← initMem_toIface]
      exact hchain _ ⟨R, hR, rfl⟩ i _ hstep
    · rw [memAt_succ _ _ i _ hstep]
      exact endMemG_toIface x (hcov R hR i x s0 m' hst) (hrange R hR i x s0 m' hst)
  | atomic who ws =>
    have hstep : R.toIface.steps[i]? = some (.atomic who ws) := by
      simp [SailRun.toIface, hst, SailStep.toIface]
    exact ⟨memAt_succ _ _ i _ hstep, hos _ ⟨R, hR, rfl⟩ i who ws hstep⟩

end CertiFFI.Card.Rules.Release.Export.MemModelRun
