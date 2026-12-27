/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelRunTrace
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecEnd
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRead
public import IsaWitness.Release.Export.MemModelRunObservation
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.Trace
open IsaWitness.Std.MemModel.Bridge (memAt runLog runLog_take_succ stepLog)
open IsaWitness.Std.MemModel.Bridge (RunStep RunTrace)
open IsaWitness.Std.MemModel.Bridge.RunStep (atomic cycle)
public section
/-!
# Option B (B1): Sail-format run carrier, linearized log, and prefix/offset lemmas

Defines the Sail-format run carrier `RunTrace` (sequence of `RunStep.cycle` hardware cycles and
`RunStep.atomic` external OS/environment byte-write blocks), its linearized Sail event log
`runLog`, its sequential prefix memory `memAt`, and its linearized single-thread `HwTrace` proof
device `asTrace` (`docs/memmodel/O-LINUX-B.md`, B1).

`asTrace R` is a proof device ONLY — C2 (`ConformsRunV2`) is NOT stated over `asTrace R`; B3–B5
will construct the linearized execution from a multi-agent realizing execution +
`BlocksAtBoundaries` and restrict `obs_eq_replay` back to each cycle `i`.

Key lemmas:
* `atomicEvent_covered`, `atomicEvent_inRange`, `atomicLog_covered`, `atomicLog_inRange`.
* `memFn_replayWrites_atomicLog`: replaying `atomicLog ws` agrees with functional byte-write
  application (`applyWritesFn`, identical to `Conformance.applyWrites`).
* `bytesOfLog_length_indep`: `(bytesOfLog cls log m acc inst).length` is independent of `m`,
  `acc`, and `inst`, giving exact `List.flatMap` length accounting for `runLog` and `runObs`.
* `runLog_take_succ`, `memAt_zero`, `memAt_succ`, `runBs_take_succ`, `runObs_cycle_eq`.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

theorem runLog_append (m : Std.ExtHashMap Nat (BitVec 8)) (a b : List RunStep) :
    runLog ⟨m, a ++ b⟩ = runLog ⟨m, a⟩ ++ runLog ⟨m, b⟩ := by
  simp [runLog, List.flatMap_append]

theorem memAt_zero (R : RunTrace) : memAt R 0 = R.init := rfl

theorem runBs_take_succ (R : RunTrace) (i : Nat) (st : RunStep) (h : R.steps[i]? = some st) :
    ∃ acc' inst',
      bytesOfLog armCls (runLog ⟨R.init, R.steps.take (i + 1)⟩) R.init 0 0 =
        bytesOfLog armCls (runLog ⟨R.init, R.steps.take i⟩) R.init 0 0 ++
          bytesOfLog armCls (stepLog st) (memAt R i) acc' inst' := by
  rw [runLog_take_succ R i st h]
  exact bytesOfLog_append armCls _ _ R.init 0 0

end CertiFFI.Card.Rules.Std.MemModel.Bridge
