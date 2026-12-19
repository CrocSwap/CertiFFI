/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Release.Export.InstructionData.ReadTerminalDefs

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Release.Instruction.Lanes
namespace CertiFFI.Card.Execution.Memory.Triple
set_option autoImplicit false

def Finished (s u : State) : Prop :=
  ReadTerminal s u ∧ ∃ t, SyncEnd u t

end CertiFFI.Card.Execution.Memory.Triple
