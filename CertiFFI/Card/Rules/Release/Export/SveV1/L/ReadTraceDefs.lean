/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.Proof.SveV1.L.Lane

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Std.SveV1
open Bytes

set_option autoImplicit false

def ReadTraceBI {p vl : Nat} (m : BitVec p) (d : Fin 32)
    (addr : Int → BitVec 64) (a : AccessDescriptor) (init : BitVec vl)
    (s z t : State) : Prop :=
  let active := fun i : Nat => Mask.active m 8 i
  let read := fun i : Nat => Mem_read (addr i) 1 a
  let ids := (List.range' 0 p).filter active
  ∃ (u : State) (result : BitVec vl) (upper : Bool),
    Completed read ids s u ∧ z.events = u.events ∧ z.mem = u.mem ∧
    ((List.range' 0 p).foldlM (laneFill active read) init) s = .ok result u ∧
    (writeZ d result).run u = .ok () z ∧
    t.regs._Z = (SimdReg.updateZ d
      (SimdReg.updatedZValue u.regs._Z[d] result vl upper) u.regs)._Z ∧
    ∀ j < p, (active j = false ∧ (t.regs._Z[d]).extractLsb' (8*j) 8 = 0#8) ∨
      (active j = true ∧
        let pre := (List.range' 0 j).filter active
        ∃ before after tail, ids = pre ++ j :: tail ∧
          Completed read pre s before ∧
          read j before = .ok ((t.regs._Z[d]).extractLsb' (8*j) 8) after ∧
          Completed read tail after u)

end CertiFFI.Card.Rules.Std.SveV1
