/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveStoreEvents
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FinishControl
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.Release.Export.SveV1.Step

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.SimdLength Leak
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000
attribute [local instance] stepSupplier

theorem loadFinishError (w : BitVec 32) (imm : Bool)
    (u : State) (ram : DataMemoryBacked u) (mem : Mem.Store.MemPremises u)
    (inv : ExecInvW [] u u) (e : exception) (t : State)
    (bad : (loadFinish w imm (lengthAt u.regs).toNat).run u = .error (.User e) t) :
    e = .Error_ExceptionTaken () := by
  rcases loadFinishControl w imm ram inv mem with
    ⟨v, m, val, ok, _⟩ | ⟨v, va, acc, err, _⟩ | ⟨v, same, _, sp⟩
  · rw [ok] at bad
    cases bad
  · rw [err] at bad
    cases bad
    rfl
  · have regs : v.regs = u.regs := congrArg (·.regs) same
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      regs inv.1.1.1
    obtain ⟨z, fault, _⟩ := spFaultExit live (by rw [regs]; exact inv.1.1.2.1)
    rw [sp, fault] at bad
    cases bad
    rfl

theorem loadFinishLog (w : BitVec 32) (imm : Bool)
    (u : State) (ram : DataMemoryBacked u) (mem : Mem.Store.MemPremises u)
    (inv : ExecInvW [] u u) (matched : MatchesChipFull gb10 u.regs) :
    EventsPrefix u (resultState ((loadFinish w imm (lengthAt u.regs).toNat).run u)) := by
  rcases loadFinishPrefix w imm ram inv mem with
    ⟨v, m, val, ok, log, _⟩ | ⟨v, va, acc, err, log, _⟩ | ⟨v, same, _, sp⟩
  · rw [ok]
    exact log
  · rw [err]
    exact log
  · have regs : v.regs = u.regs := congrArg (·.regs) same
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      regs inv.1.1.1
    obtain ⟨z, fault, log⟩ := spFaultEvents v live (regs ▸ matched)
    rw [sp, fault]
    exact .of_eq (log.trans (congrArg (·.events) same))

theorem loadDecoderLog {real : Type} [SailReal real] {w : BitVec 32} {imm : Bool}
    {x : State} (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ready : Ready (if imm then .ld1bBi else .ld1bBr) x)
    (hit : let key : DeltaKey := if imm then .ld1bBi else .ld1bBr
           w &&& key.desc.mask = key.desc.value)
    (post : RegisterExit ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)) :
    EventsPrefix x (resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)) := by
  cases imm
  · obtain ⟨a, rfl⟩ := Ld1bBr.encode_onto w hit
    refine byteDecoderLog _ ld1bBrStep IsaWitness.Forms.Impl.Forms.Sve.Ld1bBr.body rfl
      a x ready matched ram mem inv (a.rm == 31#5) (loadFinish (Ld1bBr.encode a) false)
      ?_ ?_ ?_ post
    · intro b
      simp only [loadFinish, Bool.false_eq_true, ite_false,
        Ld1bBr.field_rm, Ld1bBr.field_pg, Ld1bBr.field_rn, Ld1bBr.field_zt]
      rfl
    · exact fun _ => loadFinishError _ false
    · exact fun _ => loadFinishLog _ false
  · obtain ⟨a, rfl⟩ := Ld1bBi.encode_onto w hit
    refine byteDecoderLog _ ld1bBiStep IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.body rfl
      a x ready matched ram mem inv false (loadFinish (Ld1bBi.encode a) true) ?_ ?_ ?_ post
    · intro b
      simp only [loadFinish, ite_true, Ld1bBi.field_imm4,
        Ld1bBi.field_pg, Ld1bBi.field_rn, Ld1bBi.field_zt]
      rfl
    · exact fun _ => loadFinishError _ true
    · exact fun _ => loadFinishLog _ true

end CertiFFI.Card.Execution.Std.SveV1
