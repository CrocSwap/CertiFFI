/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FaultPostDefs
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Byte

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace CertiFFI.Card.Rules.Std.SveV1

set_option autoImplicit false

def LoadPrefixBI (ids : List Nat) (addr : Int → BitVec 64) (acc : AccessDescriptor)
    (s z : State) : Prop :=
  ∃ done, ∃ i : Nat, ∃ rest u, ids = done ++ i :: rest ∧
    Completed (fun j => Mem_read (addr j) 1 acc) done s u ∧
    u.regs = s.regs ∧ ExecInvW [] s u ∧
    Mem_read (addr i) 1 acc u = .error (.User (.Error_ExceptionTaken ())) z ∧
    SveAbortTrace (addr i) acc s.regs z ∧ FaultPostBI (addr i) acc u z

end CertiFFI.Card.Rules.Std.SveV1
