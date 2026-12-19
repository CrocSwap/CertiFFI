/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveByteDecode
public import IsaWitness.Release.Export.SveV1.S.Finish
public import IsaWitness.Release.Export.SveV1.B

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000

theorem validBr {rm : BitVec 5} (ok : (rm == 31#5) = false) : rm.toNat ≠ 31 := by
  intro eq
  have same : rm = 31#5 := BitVec.eq_of_toNat_eq eq
  rw [same] at ok
  cases ok

theorem storeDecode {real : Type} [SailReal real] {w : BitVec 32} {imm : Bool}
    {x : State} (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ready : Ready (if imm then .st1bBi else .st1bBr) x)
    (hit : let key : DeltaKey := if imm then .st1bBi else .st1bBr
           w &&& key.desc.mask = key.desc.value)
    (finish : (imm = false → (w.extractLsb' 16 5).toNat ≠ 31) →
      ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u → ExecInvW [] u u →
      let result := (storeFinish w imm (lengthAt u.regs).toNat).run u
      (∃ z, result = .ok () z ∧ CycleExecReady z ∧
        z.regs._PC = u.regs._PC ∧ z.regs.__BranchTaken = u.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = u.regs.__ThisInstrEnc) ∨
        (∃ z va acc, result = .error (.User (.Error_ExceptionTaken ())) z ∧
          acc.acctype = .AccessType_SVE ∧ SveAbortTrace va acc u.regs z) ∨
        ∃ v, v.regs = u.regs ∧ result = AArch64_SPAlignmentFault () v) :
    let key : DeltaKey := if imm then .st1bBi else .st1bBr
    let decode : SailM Unit := __DecodeExecute (real := real) .__A64 w
    RegisterRelease x key.desc.see decode ∧
      ∀ z, decode x = .ok () z →
        z.regs._PC = x.regs._PC ∧ z.regs.__BranchTaken = x.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = x.regs.__ThisInstrEnc := by
  cases imm
  · obtain ⟨a, rfl⟩ := St1bBr.encode_onto w hit
    refine byteDecode _ st1bBrStep IsaWitness.Forms.Impl.Forms.Sve.St1bBr.body rfl
      a x ready matched ram mem inv (a.rm == 31#5) (storeFinish (St1bBr.encode a) false) ?_ ?_
    · intro b
      simp only [storeFinish, Bool.false_eq_true, ite_false, St1bBr.field_size,
        St1bBr.field_rm, St1bBr.field_pg, St1bBr.field_rn, St1bBr.field_zt]
      rfl
    · intro ok
      exact finish (fun _ => by rw [St1bBr.field_rm]; exact validBr ok)
  · obtain ⟨a, rfl⟩ := St1bBi.encode_onto w hit
    refine byteDecode _ st1bBiStep IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body rfl
      a x ready matched ram mem inv false (storeFinish (St1bBi.encode a) true) ?_ ?_
    · intro b
      simp only [storeFinish, ite_true, St1bBi.field_size, St1bBi.field_imm4,
        St1bBi.field_pg, St1bBi.field_rn, St1bBi.field_zt]
      rfl
    · exact fun _ => finish (by intro h; cases h)

end CertiFFI.Card.Execution.Std.SveV1
