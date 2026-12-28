/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.LoopBitfield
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
  simp [diff]

theorem xorX (rm rn rd : BitVec 5) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_EOR false
      (LogicalShift.Eor.operands ⟨1,0,rm,0,rn,rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] ^^^ g[rm.toNat] := by
  change (IsaWitness.Release.Export.KitL1.rd64G rn g ^^^ (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem bicX (rm rn rd : BitVec 5) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_AND true
      (LogicalShift.Bic.operands ⟨1,0,rm,0,rn,rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] &&& ~~~g[rm.toNat] := by
  change (IsaWitness.Release.Export.KitL1.rd64G rn g &&& ~~~(IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem subX (pc sp : BitVec 64) (rd rn : BitVec 5) (imm : BitVec 12)
    (hn : rn.toNat < 31) :
    (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1,rd,rn,imm,0⟩ (snapRegs pc g sp 0#4)).1 =
      g[rn.toNat] - imm.setWidth 64 := by
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  simp only [IsaWitness.Release.Export.KitL1.op64U, dite_eq_left hn]
  rfl

theorem zeroW (rd : BitVec 5) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,0,rd⟩ g = 0#64 := by
  change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,0,0⟩ (Vector.replicate 31 0) = 0#64
  decide +kernel

theorem zeroOrr (sf : BitVec 1) (rd : BitVec 5) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨sf,0,31,0,31,rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 = 0#64 := by
  have casesSf : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  rcases casesSf sf with h | h <;> subst sf
  · change (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨0,0,31,0,31,0⟩) (IsaWitness.Release.Export.KitL1.onGpr (Vector.replicate 31 0))).1 = 0#64
    decide +kernel
  · change (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1,0,31,0,31,0⟩) (IsaWitness.Release.Export.KitL1.onGpr (Vector.replicate 31 0))).1 = 0#64
    decide +kernel

theorem andX (rm rn rd : BitVec 5) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_AND false
      (LogicalShift.And.operands ⟨1,0,rm,0,rn,rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] &&& g[rm.toNat] := by
  change (IsaWitness.Release.Export.KitL1.rd64G rn g &&& (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem orX (rm rn rd : BitVec 5) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1,0,rm,0,rn,rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] ||| g[rm.toNat] := by
  change (IsaWitness.Release.Export.KitL1.rd64G rn g ||| (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem addLslX (rm rn rd : BitVec 5) (k : BitVec 6)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (AddSubShift.result false false ⟨1,0,rm,k,rn,rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] + (g[rm.toNat] <<< k.toNat) := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g)
    (AddSubImm.opnd2 false (IsaWitness.Release.Export.KitL1.rd64G rm g <<< k.toNat)) (AddSubImm.cin false)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_add64, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem subLslX (rm rn rd : BitVec 5) (k : BitVec 6)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (AddSubShift.result false true ⟨1,0,rm,k,rn,rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] - (g[rm.toNat] <<< k.toNat) := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g)
    (AddSubImm.opnd2 true (IsaWitness.Release.Export.KitL1.rd64G rm g <<< k.toNat)) (AddSubImm.cin true)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_sub64, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem subRegX (rm rn rd : BitVec 5) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (AddSubShift.result false true ⟨1,0,rm,0,rn,rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] - g[rm.toNat] := by
  simpa using subLslX g rm rn rd 0 hm hn

private theorem lowWord (n : Nat) :
    ArmFull.Functions.integer_subrange (n : Int) 63 0 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 (n : Int))).toNat = (BitVec.ofNat 64 n).toNat
  rw [BitVec.ofInt_natCast]
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (show 2 ^ 64 ∣ 2 ^ 65 from ⟨2, by decide⟩)]

private theorem maddValue (rm ra rn rd : BitVec 5) :
    mulVal (Multiply.Madd.op ⟨1,rm,ra,rn,rd⟩) (Multiply.Madd.operands ⟨1,rm,ra,rn,rd⟩) g =
      IsaWitness.Release.Export.KitL1.rd64G ra g + IsaWitness.Release.Export.KitL1.rd64G rn g * IsaWitness.Release.Export.KitL1.rd64G rm g := by
  change ArmFull.Functions.integer_subrange
      (((IsaWitness.Release.Export.KitL1.rd64G ra g).toNat : Int) + ((IsaWitness.Release.Export.KitL1.rd64G rn g).toNat : Int) *
        ((IsaWitness.Release.Export.KitL1.rd64G rm g).toNat : Int)) 63 0 = _
  rw [← Int.natCast_mul, ← Int.natCast_add, lowWord]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod_mod]

theorem maddX (rm ra rn rd : BitVec 5)
    (hm : rm.toNat < 31) (ha : ra.toNat < 31) (hn : rn.toNat < 31) :
    mulVal (Multiply.Madd.op ⟨1,rm,ra,rn,rd⟩) (Multiply.Madd.operands ⟨1,rm,ra,rn,rd⟩) g =
      g[ra.toNat] + g[rn.toNat] * g[rm.toNat] := by
  rw [maddValue, WordResult.read64 g ra ha, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem mulX (rm rn rd : BitVec 5) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    mulVal (Multiply.Madd.op ⟨1,rm,31,rn,rd⟩) (Multiply.Madd.operands ⟨1,rm,31,rn,rd⟩) g =
      g[rn.toNat] * g[rm.toNat] := by
  rw [maddValue, WordResult.read64 g rn hn, WordResult.read64 g rm hm,
    show IsaWitness.Release.Export.KitL1.rd64G 31 g = 0#64 by rfl, BitVec.zero_add]

theorem lsrX (rn rd : BitVec 5) (r : BitVec 6) (wm tm : BitVec 64)
    (hn : rn.toNat < 31) (ht : tm = IsaWitness.Release.Export.KitL1.lowMask64 (64 - r.toNat))
    (hw : wm &&& tm = tm) :
    IsaWitness.Release.Export.KitL1.bitfieldG false true ⟨1,1,r,63,rn,rd⟩ wm tm g = g[rn.toNat] >>> r.toNat := by
  have src : IsaWitness.Release.Export.KitL1.operandG 64 rn g = g[rn.toNat] := by
    unfold IsaWitness.Release.Export.KitL1.operandG LogicalImm.operand AddSubShift.rd64 IsaWitness.Release.Export.KitL1.onGpr
    simp [hn, Nat.ne_of_lt hn]
  change BitVec.setWidth 64 (Bitfield.result false true (IsaWitness.Release.Export.KitL1.operandG 64 rd g)
    (IsaWitness.Release.Export.KitL1.operandG 64 rn g) r.toNat (63#6).toNat wm tm) = _
  rw [IsaWitness.Release.Export.KitL1.lsr64 _ _ _ _ _ _ r.isLt ht hw, BitVec.setWidth_eq, src]

/-- If both high bits are clear, extracting the high bit after subtracting
one from the XOR and clearing the second operand tests equality. -/
theorem equalityBit (a b : BitVec 64) (ha : a.toNat < 2^63) (hb : b.toNat < 2^63) :
    (((a ^^^ b) - 1#64) &&& ~~~b) >>> 63 = (if a == b then 1#64 else 0#64) := by
  by_cases same : a = b
  · subst a
    rw [BitVec.xor_self, show (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 by rfl,
      BitVec.allOnes_and, beq_self_eq_true, ite_eq_left rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  · rw [beq_false_of_ne same, ite_eq_right (by decide)]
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

/-- Normalize a masked result at the width that contains all retained bits. -/
def maskedWord (x : BitVec 32) (m : BitVec 64) : BitVec 64 :=
  (x &&& m.setWidth 32).setWidth 64

theorem mask_low (x m : BitVec 64) (h : m.toNat < 4294967296) :
    x &&& m = maskedWord (WordResult.low x) m := by
  have bound : (x &&& m) < BitVec.twoPow 64 32 := by
    rw [BitVec.lt_def, BitVec.toNat_twoPow_of_lt (by decide), BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right h
  have eq := BitVec.setWidth_setWidth_eq_self bound
  rw [BitVec.setWidth_and] at eq
  exact eq.symm

theorem low_sub (x y : BitVec 64) :
    WordResult.low (x - y) = WordResult.low x - WordResult.low y := by
  change (x - y).setWidth 32 = x.setWidth 32 - y.setWidth 32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have := y.isLt
  omega

theorem low_or (x y : BitVec 64) :
    WordResult.low (x ||| y) = WordResult.low x ||| WordResult.low y := by
  change (x ||| y).setWidth 32 = x.setWidth 32 ||| y.setWidth 32
  exact BitVec.setWidth_or

theorem low_const (n : Nat) :
    WordResult.low (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  exact BitVec.setWidth_ofNat_of_le (show 32 ≤ 64 by decide) n

theorem shiftFactor {w : Nat} (x : BitVec w) (n : Nat) :
    x <<< n = x * BitVec.ofNat w (2 ^ n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

/-- Clearing the low bits rounds down the unbounded sum before truncation.
The offset may carry past the top of the machine word. -/
theorem alignMask {w : Nat} (x : BitVec w) (offset k : Nat) (hk : k ≤ w) :
    (x + BitVec.ofNat w offset) &&& (BitVec.allOnes w <<< k) =
      BitVec.ofNat w (((x.toNat + offset) / 2 ^ k) * 2 ^ k) := by
  rw [← BitVec.shiftLeft_ushiftRight]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have factor : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [Nat.mul_comm _ (2 ^ k), Nat.mul_comm ((x.toNat + offset) / 2 ^ k), factor,
    Nat.mod_mul_right_div_self, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
    Nat.mod_mod]

end CertiFFI.Card.Entry.CallSafety.Scalar
end
