/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Trap
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.FinishControl

open IsaWitness.Std.SveV1 (storeFinishControlFull)
public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open Sail ArmFull ArmFull.Functions UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

theorem sve_abort_return {addr : BitVec 64} {a : AccessDescriptor} {r : Regs} {z : State}
    (trace : SveAbortTrace addr a r z) :
    (z.regs.PSTATE.EL = EL1 ∨ z.regs.PSTATE.EL = EL2) ∧
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = r._PC :=
  ⟨(abortEntry trace).1, (abortSaved trace).1⟩

/-- A load receipt uses the entry registers directly. A store receipt may
start after choice draws with the same architectural registers. -/
theorem sve_byte_return {u z : State}
    (fault : (∃ va a, SveAbortTrace va a u.regs z) ∨
      (∃ v : State, v.regs = u.regs ∧ ∃ va a, SveAbortTrace va a v.regs z)) :
    (z.regs.PSTATE.EL = EL1 ∨ z.regs.PSTATE.EL = EL2) ∧
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = u.regs._PC := by
  rcases fault with ⟨_, _, trace⟩ | ⟨_, eq, _, _, trace⟩
  · exact sve_abort_return trace
  · rw [eq] at trace
    exact sve_abort_return trace

theorem storeByteReturn {W : Footprint} {sX s t : State} (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (base : (w.extractLsb' 5 5).toNat ≠ 31)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (bad : (storeFinish w imm (planOf s w true imm).vlBits).run s =
      .error (.User (.Error_ExceptionTaken ())) t) :
    (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
    t.regs.bank_BitVec_64 (Exception.elrOf t.regs.PSTATE.EL) = s.regs._PC := by
  rcases storeFinishControlFull w imm valid ram inv memory with
    ⟨_, ok, _⟩ | ⟨_, _, _, err, _, trace, _⟩ | ⟨_, _, sp, _⟩
  · rw [bad] at ok; cases ok
  · rw [bad] at err; cases err
    exact sve_byte_return (.inl ⟨_, _, trace⟩)
  · exact False.elim (base sp)

theorem byteTags (s t : State) : t.tags = s.tags := Subsingleton.elim _ _

end CertiFFI.Card.Rules.Std.SveV1
