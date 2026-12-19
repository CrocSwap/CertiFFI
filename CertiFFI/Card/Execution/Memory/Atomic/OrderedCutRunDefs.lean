/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutReplayDefs
public import IsaWitness.ModelIface.Step.Export.InstructionData.CallLogs

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std.UserView
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false

def imageByte (s : State) (q : BitVec 64) := s.mem.getD q.toNat 0

def CallReplays (H : Handler) (W : WriteFnR) (cs : List CallKind) : Prop :=
  ∀ {α : Type} (c : Call α), c.kind ∈ cs → ∀ s v t, H c s = .ok v t →
    ∀ q, imageByte t q = replayWrites (imageByte s) (W s.regs c v) q

end CertiFFI.Card.Execution.Std.Leak
