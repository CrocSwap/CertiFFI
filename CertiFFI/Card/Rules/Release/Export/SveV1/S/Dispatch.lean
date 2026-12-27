/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.B.Dispatch
public import IsaWitness.Release.Export.SveStoreFrame

open IsaWitness.Std.SveV1 (storeFinishError)
public section
open IsaWitness.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000
theorem storeDispatch {real : Type} [SailReal real] {w : BitVec 32} {imm : Bool}
    {x : State} (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ready : Ready (if imm then .st1bBi else .st1bBr) x)
    (hit : let key : DeltaKey := if imm then .st1bBi else .st1bBr
           w &&& key.desc.mask = key.desc.value) :
    let key : DeltaKey := if imm then .st1bBi else .st1bBr
    let s := {x with regs := Register.SEE.set key.desc.see x.regs}
    let result := (__DecodeExecute (real := real) .__A64 w : SailM Unit) x
    let invalid := if imm then false else (w.extractLsb' 16 5 == 31#5)
    (∃ v, GateFrame s v ∧ BodyPath v result ∧ BeforeEntry v result) ∨
      (invalid = false ∧ ∃ u, GateFrame s u ∧
        result = (storeFinish w imm (lengthAt u.regs).toNat).run u) := by
  cases imm
  · obtain ⟨a, rfl⟩ := St1bBr.encode_onto w hit
    simp only [Bool.false_eq_true, ite_false, St1bBr.field_rm]
    refine byteDispatch _ st1bBrStep IsaWitness.Forms.Impl.Forms.Sve.St1bBr.body rfl
      a x ready matched ram mem inv (a.rm == 31#5) (storeFinish (St1bBr.encode a) false)
      ?_ ?_
    · intro b
      simp only [storeFinish, Bool.false_eq_true, ite_false, St1bBr.field_size,
        St1bBr.field_rm, St1bBr.field_pg, St1bBr.field_rn, St1bBr.field_zt]
      rfl
    · intro ok
      apply storeFinishError
      intro _ eq
      rw [St1bBr.field_rm] at eq
      have same : a.rm = 31#5 := BitVec.eq_of_toNat_eq eq
      rw [same] at ok
      cases ok
  · obtain ⟨a, rfl⟩ := St1bBi.encode_onto w hit
    refine byteDispatch _ st1bBiStep IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body rfl
      a x ready matched ram mem inv false (storeFinish (St1bBi.encode a) true) ?_ ?_
    · intro b
      simp only [storeFinish, ite_true, St1bBi.field_size, St1bBi.field_imm4,
        St1bBi.field_pg, St1bBi.field_rn, St1bBi.field_zt]
      rfl
    · exact fun _ => storeFinishError _ true (by intro h; cases h)

end CertiFFI.Card.Rules.Std.SveV1
