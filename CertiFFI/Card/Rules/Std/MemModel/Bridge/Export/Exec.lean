/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRead
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecSC
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.ExecIface
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecEnd
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeCarrier
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.LinearizeOb
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.ObsChain
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.SideFlagsOnly
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.ObsChainOutside
public import IsaWitness.Std.MemModel.Interface.Thread
@[expose] public section
/-!
# AX-bridge B3 export: the candidate execution of a Sail run

`runExec log m` is the candidate execution of a Sail event log `log` run from memory `m`: byte
events of the accesses `Thread.armCls` classifies as explicit, initial writes holding `m`, `po`
in log order. `runHwRun log m st` is its C2 run record (`Conformance.HwRun`), with the
single-threaded predicate `st` supplied by the deployment (reviewer-2 MED-2): the replay is the
real memory only if no other agent writes those bytes during the run.

* `exec_wellFormed`: it is well-formed for every variant; `runHwRun_realizes` is C2's
  `Conformance.Realizes` for this replay execution.
* `exec_singlePE`: it is a `SinglePE.SinglePEExec` for every variant.
* `realizes_ofSailRuns`, `singlePE_ofSailRuns`: replay-execution sanity checks only. They are
  **not** discharges of C2's O-B3a/O-B3b: `SailRuns` assumes that every hardware run's execution
  is the replay execution, i.e. that the hardware's read values are the replay values, which for
  one thread is per-thread SC, the conclusion C2 is meant to deliver (reviewer-2 HIGH-B3h). The
  discharge is restated over the observed-trace execution: `Bridge.Trace` (`HwTrace`,
  `RealizesTrace`, `realizesTrace_realizes`, `realizesTrace_singlePE`), whose read values are the
  hardware's observations and whose `rf` is existential.
* `obs_eq_replay` (B3c): a `Cat.Consistent` execution realizing a hardware run observes, at
  every read byte, the replay value (the byte `bytesOfLog` carries, i.e. what Sail's read
  returns there, `Thread.read_after`). Uses the internal axioms `coRW` and `coWM` of
  `Cat.Consistent` directly.
* `userCycleSCRun` (`Bridge.ExecRun`; `topLevel_userCycleSCRun` in `Export.Core`): with the
  deployment premise `HwISA` (named premise, Doug D1684; a hypothesis, no axiom: the hardware ran
  from its initial state `s0` with some memory whose explicit reads gave its observations, other
  reads agreeing with the trace's memory, `Side`) and `ReadLogged`, the Sail run from `s0` with
  the trace's memory is the hardware's run (result and final state up to the memory replay) and
  logs the trace's log (`UserCycleSCRun`, derived). `Side`'s scope: instruction fetches and
  translation-table walks are not cat events; it excludes self- or cross-modifying code without
  IC + ISB, and stale-TLB or walk-incoherence effects.

* C2 interface (`Bridge.ExecIface`, launch-1's `Conformance.HwTrace`): `toIface`;
  `realizesV2_bridge` (every `RealizesTraceV2` execution of `toIface x` is a bridge realization);
  `singlePE_obligationV2` (O-B3b V2, for `SailFormat` deployments) and `userSCRun_obligationV2`
  (O-B3c V2 with `Sequential`: observations = replay values, `obs_eq_replay_seq`).

Names (reviewer-2 LOW-1): `Bridge.HwTrace` is the bridge's hardware run (log, memory, byte
observations); `Conformance.HwTrace` is C2's generic observed trace, and `toIface` maps the first
to the second. `Bridge.UserCycleSCRun` is the run-level conclusion (run equality and log;
`b3_userCycleSCRun` in `Export.Core`, THE B3 conclusion); the V2 obligation's predicate
parameter is discharged with the weaker `ObsIsReplay` (observations = replay values).

OPEN (named, oracle form; raised with Doug): "the hardware, answering each read with its
observation, executes exactly Sail's run". A read's value is not observable in a Sail run, so
this needs a read-oracle (or value-carrying log) semantics of the model. Estimate: a model-side
hook in the vendored runtime (`readBytes` consulting an oracle), then a closure property over the
`__TopLevel` cone with the R0 builder (11.7k functions, about 40 s): 3 to 5 pieces after the hook.
OPEN (multi-thread step): `sm` single-copy atomicity of multi-byte accesses; LRCPC3 strength
(reviewer-2 MED-B3f).
* `exec_val`: every event's value is the byte Sail wrote or read (read values are the replay of
  the earlier logged writes on `m`, which is the memory Sail reads, `MemReify`), when every logged
  write with a value is classified and every access lies below `2 ^ 64`. (A run with a hardware
translation-table update, `AK_ttw` write, is not `Covered`; reviewer-2 LOW-1.)

The read values are the run's (reviewer-2 MED-1): `Thread.read_after` shows that after a
`MemReify` prefix that logged `d`, a successful Sail read returns `readList (replayWrites d m)`,
which is what `bytesOfLog` gives that read (`Thread.bytesOfLog_append`).

Non-vacuity: `Witness` (a 1-byte store forwarded to an 8-byte load) satisfies all of these.

Scope: single-thread internal axioms only (no barriers, register events or dependencies; see
`Bridge.Exec`). Chip-agnostic (D1629).
-/

open Sail

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge

/-- The candidate execution of a Sail log run from memory `m`. -/
abbrev runExec (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8)) :
    CandidateExec (Thread.BEv (Thread.bytesOfLog Thread.armCls log m 0 0)) :=
  Thread.toExec _ (Thread.memFn m)

/-- The C2 run record of a Sail log run from memory `m`, single-threaded when `st` holds. -/
def runHwRun (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8))
    (st : Prop) : Conformance.HwRun :=
  ⟨_, runExec log m, st⟩

theorem exec_wellFormed (v : Variant) (bs : List Thread.BAcc) (m0 : Addr → BitVec 8) :
    (Thread.toExec bs m0).WellFormed v :=
  Thread.toExec_wellFormed v m0

theorem runHwRun_realizes (v : Variant) (log : List Sail.ConcurrencyInterfaceV1.Event)
    (m : Std.ExtHashMap Nat (BitVec 8)) (st : Prop) :
    Conformance.Realizes v (runHwRun log m st) (runHwRun log m st).exec :=
  ⟨rfl, Thread.toExec_wellFormed v _⟩

theorem exec_singlePE (v : Variant) (bs : List Thread.BAcc) (m0 : Addr → BitVec 8) :
    Nonempty (SinglePE.SinglePEExec v (Thread.toExec bs m0)) :=
  ⟨Thread.toExec_singlePE v m0⟩

/-- A deployment predicate whose executed runs are replay executions of Sail logs. This assumes
the hardware's read values are the replay values (per-thread SC); see the module doc. -/
def SailRuns (Executes : Conformance.HwRun → Prop) : Prop :=
  ∀ x, Executes x → ∃ log m st, x = runHwRun log m st

/-- Replay-execution sanity: `BridgeRealizesObligation` under `SailRuns`. Not a discharge of
C2's O-B3a (`SailRuns` assumes per-thread SC). -/
theorem realizes_ofSailRuns (v : Variant) (Executes : Conformance.HwRun → Prop)
    (h : SailRuns Executes) : Conformance.BridgeRealizesObligation v Executes := by
  intro x hx
  obtain ⟨log, m, st, rfl⟩ := h x hx
  exact runHwRun_realizes v log m st

/-- Replay-execution sanity: `BridgeSinglePEObligation` under `SailRuns`. Not a discharge of
C2's O-B3b (`SailRuns` assumes per-thread SC). -/
theorem singlePE_ofSailRuns (v : Variant) (Executes : Conformance.HwRun → Prop)
    (h : SailRuns Executes) : Conformance.BridgeSinglePEObligation v Executes := by
  intro x hx _
  obtain ⟨log, m, st, rfl⟩ := h x hx
  exact exec_singlePE v _ _

theorem exec_val (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8))
    (hc : ∀ e ∈ log, Thread.Covered Thread.armCls e) (hr : ∀ e ∈ log, Thread.InRange e)
    (i : Fin (Thread.bytesOfLog Thread.armCls log m 0 0).length) :
    Thread.evVal (Thread.memFn m) (.inl i) = (Thread.bytesOfLog Thread.armCls log m 0 0)[i].val :=
  Thread.toExec_val Thread.armCls log m hc hr i

end CertiFFI.Card.Rules.Std.MemModel.Bridge
