/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Exit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Control
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Fault
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.UserView.Export.SveV1.V
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem Bytes IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local instance] stepSupplier

open IsaWitness.Std.SimdLength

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

theorem loadReadTrace {p vl : Nat} (m : BitVec p) (d : Fin 32) (addr : Int → BitVec 64)
    (a : AccessDescriptor) (data : BitVec 8) (init : BitVec vl) {s z t : State}
    (length : vl = 128) (count : p = vl / 8)
    (pass : (load m d p addr a data init).run s = .ok () z)
    (bank : t.regs._Z = z.regs._Z) :
    ReadTraceBI m d addr a init s z t := by
  obtain ⟨u, result, fold, wr⟩ := laneFold m d addr a p 0 (data, init) s z pass
  obtain ⟨v, upper, out, events, memory, update⟩ := loadWrite d result u
  cases out.symm.trans wr
  refine ⟨u, result, upper, (laneComplete fold).1, events, memory, fold, wr, ?_, ?_⟩
  · rw [bank, update]
  intro j hj
  have byte : (t.regs._Z[d]).extractLsb' (8*j) 8 = result.extractLsb' (8*j) 8 := by
    rw [bank, update]
    change ((u.regs._Z.set d (SimdReg.updatedZValue u.regs._Z[d] result vl upper))[d.val]
      ).extractLsb' (8*j) 8 = _
    rw [Vector.getElem_set_self]
    have low := SimdReg.updatedZValue_vlow u.regs._Z[d] result vl (by omega) upper
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have bound : 8 * j + k < 128 := by omega
    have bit := congrArg (fun v : BitVec 128 => v.getLsbD (8 * j + k)) low
    simpa [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hk, bound, length] using bit
  rw [byte]
  exact laneResult fold j hj (by omega)

end CertiFFI.Card.Rules.Std.SveV1
