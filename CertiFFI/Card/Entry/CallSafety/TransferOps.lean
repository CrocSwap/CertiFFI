/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunEntryCallSafetyTransferOps
public import CertiFFI.Card.Entry.CallSafety.Transfer
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Card.Walk.WordResult
public import CertiFFI.Card.Rules.Release.Export.KitL1Bits

/-! Reduce the machine expressions emitted by the step lifters.
The load operand comes from the read witness for the old address. -/
open IsaWitness.Release.Export.Walk (sumX)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Transfer
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

variable (g : Vector Word 31)

theorem addImm (pc sp : Word) (rd rn : BitVec 5) (imm : BitVec 12)
    (hn : rn.toNat < 31) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1,rd,rn,imm,0⟩ (snapRegs pc g sp 0#4)).1 =
      g[rn.toNat] + imm.setWidth 64 := by
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  simp only [IsaWitness.Release.Export.KitL1.op64U, dite_eq_left hn]
  rfl

theorem addSP (pc sp : Word) (rd : BitVec 5) (imm : BitVec 12) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1,rd,31,imm,0⟩ (snapRegs pc g sp 0#4)).1 =
      sp + imm.setWidth 64 := by
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

theorem zeroX (rd : BitVec 5) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1,0,0,rd⟩ g = 0#64 := by
  change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1,0,0,0⟩ (Vector.replicate 31 0) = 0#64
  decide +kernel

theorem copyX (rm rd : BitVec 5) (hm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1,0,rm,0,31,rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rm.toNat] := by
  change (0#64 ||| (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or, WordResult.read64 g rm hm]

theorem loadX (d : Word) :
    LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth d) = d := by
  rw [IsaWitness.Release.Export.KitLoad.castWidth_same]
  exact BitVec.eq_of_toNat_eq (IsaWitness.Release.Export.KitLoad.loadVal_x_zx (by decide) d)

/-- LDRSB, LDRSH, LDRSW into X: the element is sign-extended to 64 bits. -/
theorem loadSX {bits r : Nat} (d : BitVec bits) (h : r = 64) :
    LdstKit.loadVal bits r true (Sail.BitVec.castWidth d) = d.signExtend 64 := by
  subst h
  rw [IsaWitness.Release.Export.KitLoad.castWidth_same, KitLoad.loadVal_x_sx]

/-- LDRSB, LDRSH into W: sign extension to 32 bits, the upper half is zero. -/
theorem loadSW {bits r : Nat} (d : BitVec bits) (h : r = 32) :
    LdstKit.loadVal bits r true (Sail.BitVec.castWidth d) = (d.signExtend 32).setWidth 64 := by
  subst h
  rw [IsaWitness.Release.Export.KitLoad.castWidth_same, KitLoad.loadVal_w_sx]

abbrev postG (rt rn : BitVec 5) (d cursor stride : Word) :=
  (g.setIfInBounds rt.toNat (LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth d))).setIfInBounds
    rn.toNat (cursor + stride)

theorem cursorX (rt rn : BitVec 5) (d cursor stride : Word) (hn : rn.toNat < 31) :
    (postG g rt rn d cursor stride)[rn.toNat] = cursor + stride := by
  simp only [postG, Vector.getElem_setIfInBounds_self hn]

theorem loadAdd (rt rn ra rd : BitVec 5) (d cursor stride : Word)
    (ht : rt.toNat < 31) (ha : ra.toNat < 31)
    (nt : rn.toNat ≠ rt.toNat) (na : rn.toNat ≠ ra.toNat) (ta : rt.toNat ≠ ra.toNat) :
    (AddSubShift.result false false ⟨1,0,rt,0,ra,rd⟩
      (IsaWitness.Release.Export.KitL1.onGpr (postG g rt rn d cursor stride))).1 = g[ra.toNat] + d := by
  rw [sumX _ _ _ _ ht ha]
  simp only [postG, Vector.getElem_setIfInBounds_ne ha na,
    Vector.getElem_setIfInBounds_ne ha ta, Vector.getElem_setIfInBounds_ne ht nt,
    Vector.getElem_setIfInBounds_self ht, loadX]

end CertiFFI.Card.Entry.CallSafety.Transfer
end
