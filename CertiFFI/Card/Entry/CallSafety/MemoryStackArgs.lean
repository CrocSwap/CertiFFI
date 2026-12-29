/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryValues

/-! Arguments nine and later, which the caller leaves at the stack pointer. A load from there needs an aligned stack pointer and the address
of the block. These are rules for proofs of `Works`; the claim is `Works`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk.OpStep IsaWitness.Std
set_option autoImplicit false

/-- The incoming block supplies alignment even without a local frame. -/
theorem incomingAligned {s : State} {sp : BitVec 64} {size : Nat} {ps : List Part}
    (h : sp = s.regs.SP_EL0)
    (a : (Block.base ⟨.belowSP 0, size, 16, ps, .read, false, false⟩ s).toNat % 16 = 0) :
    stackOK sp 31 := by
  change (s.regs.SP_EL0 - 0#64).toNat % 16 = 0 at a
  rw [BitVec.sub_zero, ← h] at a
  intro _
  simp [ArmFull.Functions.Align_bits, ArmFull.Functions.Align_int, ArmFull.Functions.Slice_int,
    Sail.BitVec.toNatInt, Sail.get_slice_int, ArmFull.Functions.fdiv_int]
  split
  · rename_i h
    change decide ((↑sp.toNat : Int) < 0) = true at h
    exact False.elim ((Int.not_lt.mpr (Int.natCast_nonneg _)) (of_decide_eq_true h))
  rw [show (↑sp.toNat : Int) / 16 * 16 = ↑sp.toNat by omega]
  change sp = (BitVec.ofInt 65 (↑sp.toNat)).extractLsb' 0 64
  apply BitVec.eq_of_toNat_eq
  simp <;> omega

/-- A load at the current SP plus d, after reserving N - k bytes. -/
theorem incomingAddress {s : State} {sp d : BitVec 64} {N k off : Nat}
    (h : sp = below s N + BitVec.ofNat 64 k)
    (eq : BitVec.ofNat 64 k + d = BitVec.ofNat 64 N + BitVec.ofNat 64 off) :
    sp + d = (s.regs.SP_EL0 - 0#64) + BitVec.ofNat 64 off := by
  rw [h, BitVec.add_assoc, eq, ← BitVec.add_assoc, below, BitVec.sub_add_cancel, BitVec.sub_zero]

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
