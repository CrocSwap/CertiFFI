/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.HardwareTrace

public section
namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false

/-- Who performs an atomic (non-cycle) step of a Sail-format run (mirrors
`Conformance.AtomicAgent` without crossing the `memmodel` / `memmodel-bridge` namespace
boundary). -/
inductive RunAgent where
  | os
  | env
  deriving DecidableEq

/-- One step of a Sail-format run: a hardware cycle (`HwTrace`), or an atomic OS/environment
step with its net byte writes. -/
inductive RunStep where
  | cycle (x : HwTrace)
  | atomic (who : RunAgent) (writes : List (Addr × BitVec 8))

/-- A Sail-format run: initial memory and steps in order. -/
structure RunTrace where
  init : Std.ExtHashMap Nat (BitVec 8)
  steps : List RunStep

end CertiFFI.Card.Rules.Std.MemModel.Bridge
