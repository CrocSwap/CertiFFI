/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Rules.Release.Export.KitL1BitfieldVal

/-! Local reductions for computed scalar arguments. Use the actual operand
registers at each write. No condition on a child result is needed. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Scalar
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable (g : Vector (BitVec 64) 31)

theorem written {r j : Nat} (hj : j < 31) (same : r = j) (x : BitVec 64) :
    (g.setIfInBounds r x)[j] = x := by
  subst r
  simp

theorem kept {r j : Nat} (hj : j < 31) (diff : r ≠ j) (x : BitVec 64) :
    (g.setIfInBounds r x)[j] = g[j] := by
  simp [Vector.getElem_setIfInBounds, diff, Ne.symm diff]

theorem xorX (rm rn rd : BitVec 5) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_EOR false
      (LogicalShift.Eor.operands ⟨1,0,rm,0,rn,rd⟩) (KitL1.onGpr g)).1 =
      g[rn.toNat] ^^^ g[rm.toNat] := by
  change (KitL1.rd64G rn g ^^^ (KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem bicX (rm rn rd : BitVec 5) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_AND true
      (LogicalShift.Bic.operands ⟨1,0,rm,0,rn,rd⟩) (KitL1.onGpr g)).1 =
      g[rn.toNat] &&& ~~~g[rm.toNat] := by
  change (KitL1.rd64G rn g &&& ~~~(KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem subX (pc sp : BitVec 64) (rd rn : BitVec 5) (imm : BitVec 12)
    (hn : rn.toNat < 31) :
    (KitL1.addSubImmU true ⟨1,rd,rn,imm,0⟩ (snapRegs pc g sp 0#4)).1 =
      g[rn.toNat] - imm.setWidth 64 := by
  rw [KitL1.addSubImmU_val64 _ _ _ rfl]
  simp only [KitL1.op64U, dite_eq_left hn]
  rfl

theorem lsrX (rn rd : BitVec 5) (r : BitVec 6) (wm tm : BitVec 64)
    (hn : rn.toNat < 31) (ht : tm = KitL1.lowMask64 (64 - r.toNat))
    (hw : wm &&& tm = tm) :
    KitL1.bitfieldG false true ⟨1,1,r,63,rn,rd⟩ wm tm g = g[rn.toNat] >>> r.toNat := by
  have src : KitL1.operandG 64 rn g = g[rn.toNat] := by
    unfold KitL1.operandG LogicalImm.operand AddSubShift.rd64 KitL1.onGpr
    simp [hn, Nat.ne_of_lt hn]
  change BitVec.setWidth 64 (Bitfield.result false true (KitL1.operandG 64 rd g)
    (KitL1.operandG 64 rn g) r.toNat (63#6).toNat wm tm) = _
  rw [KitL1.lsr64 _ _ _ _ _ _ r.isLt ht hw, BitVec.setWidth_eq, src]

/-- If both high bits are clear, extracting the high bit after subtracting
one from the XOR and clearing the second operand tests equality. -/
theorem equalityBit (a b : BitVec 64) (ha : a.toNat < 2^63) (hb : b.toNat < 2^63) :
    (((a ^^^ b) - 1#64) &&& ~~~b) >>> 63 = (if a == b then 1#64 else 0#64) := by
  by_cases same : a = b
  · subst a
    rw [BitVec.xor_self, show (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 by rfl,
      BitVec.allOnes_and, beq_self_eq_true, if_pos rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  · rw [beq_false_of_ne same, if_neg (by decide)]
    have nz : (a ^^^ b).toNat ≠ 0 := by
      intro h
      exact same (BitVec.xor_eq_zero_iff.mp (BitVec.eq_of_toNat_eq h))
    have lt : (a ^^^ b).toNat < 2^63 := by
      rw [BitVec.toNat_xor]
      exact Nat.xor_lt_two_pow ha hb
    have pred : ((a ^^^ b) - 1#64).toNat < 2^63 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_ofNat]
    have le : ((a ^^^ b) - 1#64).toNat &&& (~~~b).toNat ≤ ((a ^^^ b) - 1#64).toNat :=
      Nat.and_le_left
    omega

end CertiFFI.Card.Entry.CallSafety.Scalar
end
