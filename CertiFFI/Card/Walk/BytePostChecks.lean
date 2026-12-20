/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.BytePost

/-! Closed checks for the byte post-index pair: the decoder side conditions
of `Table.readBytePost` / `Table.writeBytePost` at representative operands
(positive, negative and zero offset, `SP` base, register 31 as the transfer
register, both 31), the writeback-overlap rejection, the stored zero for
register 31, and the loaded value as a zero-extended byte. Operands are given
as fields; no instruction word is written out. -/
@[expose] public section
namespace CertiFFI.Card.Walk.BytePostChecks
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
open IsaWitness.Std.Cycle (classifyForm)
set_option autoImplicit false

/-- `ldrb w3, [x1], #1`. -/
def ldPos : LdrbImmPost.Fields := ⟨1#9, 1#5, 3#5⟩
/-- `ldrb w3, [x1], #-1`. -/
def ldNeg : LdrbImmPost.Fields := ⟨-1#9, 1#5, 3#5⟩
/-- `ldrb w3, [x1], #0`. -/
def ldZero : LdrbImmPost.Fields := ⟨0#9, 1#5, 3#5⟩
/-- `ldrb w3, [sp], #16`. -/
def ldSp : LdrbImmPost.Fields := ⟨16#9, 31#5, 3#5⟩
/-- `ldrb wzr, [x1], #1`. -/
def ldZr : LdrbImmPost.Fields := ⟨1#9, 1#5, 31#5⟩
/-- `ldrb wzr, [sp], #1`. -/
def ldSpZr : LdrbImmPost.Fields := ⟨1#9, 31#5, 31#5⟩
/-- `ldrb w1, [x1], #1`: writeback overlap. -/
def ldOv : LdrbImmPost.Fields := ⟨1#9, 1#5, 1#5⟩

theorem ld_classify : ∀ x ∈ [ldPos, ldNeg, ldZero, ldSp, ldZr, ldSpZr],
    classifyForm (LdrbImmPost.encode x) = some LdrbImmPost.form := by decide +kernel
theorem ld_overlap : ∀ x ∈ [ldPos, ldNeg, ldZero, ldSp, ldZr, ldSpZr],
    LdrbImmPost.overlap x = false := by decide +kernel
theorem ld_overlap_rejected : LdrbImmPost.overlap ldOv = true := by decide +kernel
theorem ld_offsets : LdrbImmPost.offset ldPos = 1#64 ∧ LdrbImmPost.offset ldNeg = -1#64 ∧
    LdrbImmPost.offset ldZero = 0#64 ∧ LdrbImmPost.offset ldSp = 16#64 := by decide +kernel

/-- `strb w2, [x0], #1`. -/
def stPos : StrbImmPost.Fields := ⟨1#9, 0#5, 2#5⟩
/-- `strb w2, [x0], #-1`. -/
def stNeg : StrbImmPost.Fields := ⟨-1#9, 0#5, 2#5⟩
/-- `strb w2, [x0], #0`. -/
def stZero : StrbImmPost.Fields := ⟨0#9, 0#5, 2#5⟩
/-- `strb w2, [sp], #16`. -/
def stSp : StrbImmPost.Fields := ⟨16#9, 31#5, 2#5⟩
/-- `strb wzr, [x0], #1`. -/
def stZr : StrbImmPost.Fields := ⟨1#9, 0#5, 31#5⟩
/-- `strb wzr, [sp], #1`. -/
def stSpZr : StrbImmPost.Fields := ⟨1#9, 31#5, 31#5⟩
/-- `strb w0, [x0], #1`: writeback overlap. -/
def stOv : StrbImmPost.Fields := ⟨1#9, 0#5, 0#5⟩

theorem st_classify : ∀ x ∈ [stPos, stNeg, stZero, stSp, stZr, stSpZr],
    classifyForm (StrbImmPost.encode x) = some StrbImmPost.form := by decide +kernel
theorem st_overlap : ∀ x ∈ [stPos, stNeg, stZero, stSp, stZr, stSpZr],
    StrbImmPost.overlap x = false := by decide +kernel
theorem st_overlap_rejected : StrbImmPost.overlap stOv = true := by decide +kernel
theorem st_offsets : StrbImmPost.offset stPos = 1#64 ∧ StrbImmPost.offset stNeg = -1#64 ∧
    StrbImmPost.offset stZero = 0#64 ∧ StrbImmPost.offset stSp = 16#64 := by decide +kernel

/-- Register 31 as the transfer register of a byte store stores zero. -/
theorem st_zero (r : ArmFull.Regs) : storeData 8 31 r = 0 :=
  CertiFFI.Card.Rules.Release.Export.KitStore.storeData_zr 8 (Or.inl rfl) r

private theorem ld_value_at (n : Nat) (h : n = 8) (d : BitVec n) :
    (loadVal 8 32 false (Sail.BitVec.castWidth d)).toNat = d.toNat := by
  subst h
  have hd := d.isLt
  simp [loadVal, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

/-- The loaded value of `ldrb` is the byte, zero-extended. -/
theorem ld_value (d : BitVec (dbytes 8 * 8)) :
    (loadVal 8 32 false (Sail.BitVec.castWidth d)).toNat = d.toNat :=
  ld_value_at _ (by decide) d

end CertiFFI.Card.Walk.BytePostChecks
end
