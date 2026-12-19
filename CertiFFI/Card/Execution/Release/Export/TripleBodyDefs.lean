/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.TripleLoopDefs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.SimdAccess
namespace CertiFFI.Card.Execution.Memory.Triple
set_option autoImplicit false

abbrev entered (x : State) (see : Int) := {x with regs := Register.SEE.set see x.regs}

def Hit (x : State) (see : Int) (hi0 hi1 : BitVec 64) (p : Prog) : Prop :=
  ∀ s : State, s.regs = (entered x see).regs → s.mem = x.mem → Aborts hi0 hi1 s p

structure Enabled (r : Regs) : Prop where
  host : hostAt r = true
  el : el2At r = true
  uses : el2TrapUsesFpen r = true
  disabled : el2TrapFpenDisabled r = false
  trap : (hasEL3 r && el3TrapEnabled r) = false
  stream : streaming r = false

end CertiFFI.Card.Execution.Memory.Triple
