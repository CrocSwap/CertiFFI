/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Cycle.Export.InstructionData.EpilogueConditions

public noncomputable section
open IsaWitness
open Sail
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Release.Export.Host
set_option autoImplicit false

@[expose] def HostExit (pc : BitVec 64) (t : State) : Prop :=
  t.regs.PSTATE.EL ≠ 0#2 ∧ CycleEpilogueReady t ∧
    (((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 → elrAt t.regs = pc + 4#64)

end CertiFFI.Card.Execution.Release.Export.Host
