/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.Fields
public import IsaWitness.Release.Export.SveV1.S.Rows

open IsaWitness.Std.SveV1 (storeBiRows)
open IsaWitness.Std.SveV1.St1bBi (fieldsAt)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.St1bBi
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1.St1bBi
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.SimdLength
open IsaWitness.Std.UserView IsaWitness.Std.Leak Exception.SvcDecode Bytes
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

theorem selectedRows {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (start : TransferStart .st1bBi s w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (x : Fields) (word : encode x = w) :
    let vl := (lengthAt s.regs).toNat
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
    let addr := address x.imm4.toInt (lanes x vl) (base x.rn s.regs)
    let rows := dataVATraceV3 (eventDelta s t)
    EventsPrefix s t ∧
      (t.regs.PSTATE.EL = EL0 →
        rows = ((List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i).map
          (fun i : Nat => (some (addr i).toNat, 1, true))) ∧
      ∀ row ∈ rows, cycleA64Word s = some w ∧
        ∃ j : Nat, j < lanes x vl ∧ Mask.active m (width x) j = true ∧
          row = (some (addr j).toNat, 1, true) := by
  subst w
  obtain ⟨pre, _, _, full, member, _⟩ := storeBiRows start ok
  obtain ⟨ids, va⟩ := fieldsAt s x
  refine ⟨pre, ?_, ?_⟩
  · intro user
    simpa only [BytePlan.rows, ids, va] using full user
  · intro row seen
    obtain ⟨word, i, active, eq⟩ := member row seen
    rw [ids] at active
    obtain ⟨range, used⟩ := List.mem_filter.mp active
    obtain ⟨j, lt, same⟩ := List.mem_range'.mp range
    refine ⟨word, i, by omega, used, ?_⟩
    rw [va] at eq
    exact eq

end CertiFFI.Card.Rules.Std.SveV1.St1bBi
