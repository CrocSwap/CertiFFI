/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.S1

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure.WKeep
namespace CertiFFI.Card.Execution.Memory.Triple
set_option autoImplicit false

structure AtLane (x s : State) : Prop where
  mem : s.mem = x.mem
  regs : ∃ (v : Int) (z : Vector (BitVec 2048) 32),
    s.regs = (W Register._Z z (W Register.SEE v x)).regs

end CertiFFI.Card.Execution.Memory.Triple
