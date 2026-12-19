/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveActualRows
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Fields

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.SimdLength IsaWitness.Std.UserView
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak Bytes
set_option autoImplicit false
set_option maxRecDepth 18000

variable {real : Type} [SailReal real] {s t : State} {w : BitVec 32}

theorem loadMaskCountBI (start : TransferStart .ld1bBi s w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    ∃ x : Ld1bBi.Fields, Ld1bBi.encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      let n := Sail.Int.toNatChecked (Int.ediv vl 8)
      let mask := pValue (Ld1bBi.pg x) n s.regs
      (dataVATraceV3 (eventDelta s t)).length =
        ((List.range' 0 n).filter fun j : Nat => Mask.active mask 8 j).length := by
  obtain ⟨x, rfl⟩ := Ld1bBi.encode_onto w start.hit
  refine ⟨x, rfl, (actualLoadCountBI start ok user).trans ?_⟩
  have h := loadPlanLanes s (Ld1bBi.encode x) true
  simp only [Ld1bBi.field_pg] at h
  exact congrArg List.length h.symm

theorem storeMaskCountBI (start : TransferStart .st1bBi s w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    ∃ x : St1bBi.Fields, St1bBi.encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      let n := Sail.Int.toNatChecked (Int.ediv vl 8)
      let mask := pValue (St1bBi.pg x) n s.regs
      (dataVATraceV3 (eventDelta s t)).length =
        ((List.range' 0 (St1bBi.lanes x vl)).filter fun j : Nat =>
          Mask.active mask (St1bBi.width x) j).length := by
  obtain ⟨x, rfl⟩ := St1bBi.encode_onto w start.hit
  refine ⟨x, rfl, (actualStoreCountBI start ok user).trans ?_⟩
  exact congrArg List.length (St1bBi.fieldsAt s x).1

end CertiFFI.Card.Execution.Std.SveV1
