/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.LoadFinish
public import CertiFFI.Card.Execution.Release.Export.SveByteDecode
public import CertiFFI.Card.Execution.Release.Export.SveStoreDecode
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Step.Export.S3DataAbort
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

attribute [local instance] stepSupplier

theorem loadedPhase {s t : State} {d : Fin 32} {v : BitVec 2048}
    (phase : CycleExecReady s) (same : t.regs = SimdReg.updateZ d v s.regs) :
    CycleExecReady t :=
  IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same
    (Finish.vector s phase d v)

theorem loadDecode {real : Type} [SailReal real] {w : BitVec 32} {imm : Bool}
    {x : State} (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ready : Ready (if imm then .ld1bBi else .ld1bBr) x)
    (hit : let key : DeltaKey := if imm then .ld1bBi else .ld1bBr
           w &&& key.desc.mask = key.desc.value)
    (finish :
      ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u → ExecInvW [] u u →
      let result := (loadFinish w imm (lengthAt u.regs).toNat).run u
      (∃ z, result = .ok () z ∧ CycleExecReady z ∧
        z.regs._PC = u.regs._PC ∧ z.regs.__BranchTaken = u.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = u.regs.__ThisInstrEnc) ∨
        (∃ z va acc, result = .error (.User (.Error_ExceptionTaken ())) z ∧
          acc.acctype = .AccessType_SVE ∧ SveAbortTrace va acc u.regs z) ∨
        ∃ v, v.regs = u.regs ∧ result = AArch64_SPAlignmentFault () v) :
    let key : DeltaKey := if imm then .ld1bBi else .ld1bBr
    let decode : SailM Unit := __DecodeExecute (real := real) .__A64 w
    RegisterRelease x key.desc.see decode ∧
      ∀ z, decode x = .ok () z →
        z.regs._PC = x.regs._PC ∧ z.regs.__BranchTaken = x.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = x.regs.__ThisInstrEnc := by
  cases imm
  · obtain ⟨a, rfl⟩ := Ld1bBr.encode_onto w hit
    refine byteDecode _ ld1bBrStep IsaWitness.Forms.Impl.Forms.Sve.Ld1bBr.body rfl
      a x ready matched ram mem inv (a.rm == 31#5) (loadFinish (Ld1bBr.encode a) false) ?_ ?_
    · intro b
      simp only [loadFinish, Bool.false_eq_true, ite_false,
        Ld1bBr.field_rm, Ld1bBr.field_pg, Ld1bBr.field_rn, Ld1bBr.field_zt]
      rfl
    · exact fun _ => finish
  · obtain ⟨a, rfl⟩ := Ld1bBi.encode_onto w hit
    refine byteDecode _ ld1bBiStep IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.body rfl
      a x ready matched ram mem inv false (loadFinish (Ld1bBi.encode a) true) ?_ ?_
    · intro b
      simp only [loadFinish, ite_true, Ld1bBi.field_imm4,
        Ld1bBi.field_pg, Ld1bBi.field_rn, Ld1bBi.field_zt]
      rfl
    · exact fun _ => finish

end CertiFFI.Card.Execution.Std.SveV1
