/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveByteEvents
public import CertiFFI.Card.Execution.Release.Export.SveStoreFrame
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
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000
attribute [local instance] stepSupplier
open Leak

theorem storeFinishLog (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (u : State) (ram : DataMemoryBacked u) (mem : Mem.Store.MemPremises u)
    (inv : ExecInvW [] u u) (matched : MatchesChipFull gb10 u.regs) :
    EventsPrefix u (resultState ((storeFinish w imm (lengthAt u.regs).toNat).run u)) := by
  change EventsPrefix u (resultState ((storeFinish w imm (planOf u w true imm).vlBits).run u))
  rcases storeFinishPrefix w imm valid ram inv mem with
    ⟨v, ok, log, _⟩ | ⟨v, va, acc, err, log, _⟩ | ⟨v, same, _, _, sp⟩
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

theorem storeDecoderLog {real : Type} [SailReal real] {w : BitVec 32} {imm : Bool}
    {x : State} (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ready : Ready (if imm then .st1bBi else .st1bBr) x)
    (hit : let key : DeltaKey := if imm then .st1bBi else .st1bBr
           w &&& key.desc.mask = key.desc.value)
    (post : RegisterExit ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)) :
    EventsPrefix x (resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)) := by
  have valid (a : BitVec 5) (ok : (a == 31#5) = false) : a.toNat ≠ 31 := by
    intro eq
    have he : a = 31#5 := BitVec.eq_of_toNat_eq eq
    rw [he] at ok
    cases ok
  cases imm
  · obtain ⟨a, rfl⟩ := St1bBr.encode_onto w hit
    refine byteDecoderLog _ st1bBrStep IsaWitness.Forms.Impl.Forms.Sve.St1bBr.body rfl
      a x ready matched ram mem inv (a.rm == 31#5) (storeFinish (St1bBr.encode a) false)
      ?_ ?_ ?_ post
    · intro b
      simp only [storeFinish, Bool.false_eq_true, ite_false, St1bBr.field_size,
        St1bBr.field_rm, St1bBr.field_pg, St1bBr.field_rn, St1bBr.field_zt]
      rfl
    · exact fun ok => storeFinishError _ false (fun _ => by rw [St1bBr.field_rm]; exact valid _ ok)
    · exact fun ok => storeFinishLog _ false (fun _ => by rw [St1bBr.field_rm]; exact valid _ ok)
  · obtain ⟨a, rfl⟩ := St1bBi.encode_onto w hit
    refine byteDecoderLog _ st1bBiStep IsaWitness.Forms.Impl.Forms.Sve.St1bBi.body rfl
      a x ready matched ram mem inv false (storeFinish (St1bBi.encode a) true) ?_ ?_ ?_ post
    · intro b
      simp only [storeFinish, ite_true, St1bBi.field_size, St1bBi.field_imm4,
        St1bBi.field_pg, St1bBi.field_rn, St1bBi.field_zt]
      rfl
    · exact fun _ => storeFinishError _ true (by intro h; cases h)
    · exact fun _ => storeFinishLog _ true (by intro h; cases h)

end CertiFFI.Card.Execution.Std.SveV1
