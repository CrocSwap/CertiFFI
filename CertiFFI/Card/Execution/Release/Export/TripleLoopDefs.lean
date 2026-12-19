/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.UserView
open IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Memory.Triple
set_option autoImplicit false

/-- The exception and its synchronous end are produced by the program. -/
def Aborts (hi0 hi1 : BitVec 64) (s : State) (p : Prog) : Prop :=
  ∃ u t, p.run s = .error (.User (.Error_ExceptionTaken ())) u ∧
    SyncEnd u t ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
    ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
    (projRegs t).vlow 0 = hi0 +++ 0#64 ∧ (projRegs t).vlow 1 = hi1 +++ 0#64

end CertiFFI.Card.Execution.Memory.Triple
