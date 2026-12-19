/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Cycle.Export.InstructionData.EpilogueConditions

@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Memory.Lanes.Supervisor
set_option autoImplicit false

def Result (s t : State) : Prop :=
  CycleEpilogueReady t ∧
    (projRegs t = projRegs s ∨ (((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
      {projRegs t with pc := (projRegs t).pc - 4#64} = projRegs s))

end CertiFFI.Card.Execution.Memory.Lanes.Supervisor
