/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.DataVA
public import IsaWitness.ModelIface.Step.Export.InstructionData.TracePrefix
public import IsaWitness.ModelIface.Step.Export.InstructionData.MappedState

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Card.Execution.Memory.Atomic.OutOfRange
set_option autoImplicit false

def B := 0x1000000000000#64

def terminal (t : State) : Prop :=
  (∀ q, cfgAt t q = cfgAt start q) ∧ EventsPrefix start t ∧
  dataVATraceV3 (eventDelta start t) = [] ∧ t.mem = start.mem

end CertiFFI.Card.Execution.Memory.Atomic.OutOfRange
