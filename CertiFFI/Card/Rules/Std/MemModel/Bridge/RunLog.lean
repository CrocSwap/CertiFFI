/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelRunData

open IsaWitness.Std.MemModel.Bridge (RunStep RunTrace)
public section
namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false

/-- Functional byte-write application (identical to `Conformance.applyWrites`). -/
@[expose] def applyWritesFn (m : Addr → BitVec 8) (ws : List (Addr × BitVec 8)) :
    Addr → BitVec 8 :=
  ws.foldl (fun f w => fun a => if a = w.1 then w.2 else f a) m

/-- A single atomic byte write encoded as a size-1 explicit Sail `memWrite` event. -/
@[expose] def atomicEvent (w : Addr × BitVec 8) : Sail.ConcurrencyInterfaceV1.Event :=
  .memWrite w.1.toNat 1 none (.AK_explicit ⟨.AV_plain, .AS_normal⟩) (some w.2) none

/-- The Sail event log representing an atomic step's byte writes. -/
@[expose] def atomicLog (ws : List (Addr × BitVec 8)) : List Sail.ConcurrencyInterfaceV1.Event :=
  ws.map atomicEvent

/-- The Sail event log of one run step. -/
@[expose] def stepLog : RunStep → List Sail.ConcurrencyInterfaceV1.Event
  | .cycle x => x.log
  | .atomic _ ws => atomicLog ws

/-- The concatenated Sail event log of a run. -/
@[expose] def runLog (R : RunTrace) : List Sail.ConcurrencyInterfaceV1.Event :=
  R.steps.flatMap stepLog

/-- The sequential memory before step `i` of `R` (replaying the logs of the first `i` steps). -/
@[expose] def memAt (R : RunTrace) (i : Nat) : Std.ExtHashMap Nat (BitVec 8) :=
  replayWrites (runLog ⟨R.init, R.steps.take i⟩) R.init

/-- The linearized byte-access list of a run. -/
abbrev runBs (R : RunTrace) : List BAcc := bytesOfLog armCls (runLog R) R.init 0 0

/-- Byte-access offset of step `i` inside `runBs R`. -/
@[expose] def stepOffset (R : RunTrace) (i : Nat) : Nat :=
  (bytesOfLog armCls (runLog ⟨R.init, R.steps.take i⟩) R.init 0 0).length

end CertiFFI.Card.Rules.Std.MemModel.Bridge
