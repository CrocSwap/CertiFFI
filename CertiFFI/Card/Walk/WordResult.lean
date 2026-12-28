/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkWordResult
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Rules.Release.Export.KitLoadVal

/-! Low-word simplification rules for generated integer block outputs. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
variable (g : Vector (BitVec 64) 31)

def low (v : BitVec 64) := v.extractLsb' 0 32

theorem low_widen (v : BitVec 32) : low (v.setWidth 64) = v := by
  apply BitVec.eq_of_toNat_eq
  change (v.setWidth 64).toNat % 2^32 = v.toNat
  rw [BitVec.toNat_setWidth]
  have := v.isLt
  omega

theorem low_load (v : BitVec 32) :
    low (LdstKit.loadVal 32 32 false v) = v := by
  apply BitVec.eq_of_toNat_eq
  change (LdstKit.loadVal 32 32 false v).toNat % 2^32 = v.toNat
  rw [IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by decide), Nat.mod_eq_of_lt v.isLt]

theorem read (r : BitVec 5) (h : r.toNat < 31) : IsaWitness.Release.Export.KitL1.rd32G r g = low g[r.toNat] := by
  simp only [IsaWitness.Release.Export.KitL1.rd32G, Nat.ne_of_lt h, ↓reduceIte, Vector.getElem?_eq_getElem h]
  rfl

theorem add32 (dst x y : BitVec 5) :
    low (AddSubShift.result false false ⟨0#1,0#2,y,0#6,x,dst⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd32G x g + IsaWitness.Release.Export.KitL1.rd32G y g := by
  change low ((ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd32G x g)
    (AddSubImm.opnd2 false (IsaWitness.Release.Export.KitL1.rd32G y g <<< (0 : Nat))) (AddSubImm.cin false)).1.setWidth 64) = _
  rw [low_widen, IsaWitness.Release.Export.KitL1.awc_add32, BitVec.shiftLeft_zero]

theorem mov (dst x : BitVec 5) :
    low (LogicalShift.result .LogicalOp_ORR false ⟨0#1,dst,31#5,x,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd32G x g := by
  change low (((0#32) ||| (IsaWitness.Release.Export.KitL1.rd32G x g <<< (0 : Nat))).setWidth 64) = _
  rw [low_widen, BitVec.shiftLeft_zero, BitVec.zero_or]

theorem eor_ror (dst x y : BitVec 5) (a : BitVec 6) :
    low (LogicalShift.result .LogicalOp_EOR false ⟨0#1,dst,x,y,3#2,a⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd32G x g ^^^ ArmFull.Functions.ROR (IsaWitness.Release.Export.KitL1.rd32G y g) a.toNat :=
  low_widen _

theorem eor_lsr (dst x y : BitVec 5) (a : BitVec 6) :
    low (LogicalShift.result .LogicalOp_EOR false ⟨0#1,dst,x,y,1#2,a⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd32G x g ^^^ (IsaWitness.Release.Export.KitL1.rd32G y g >>> (a.toNat : Int)) :=
  low_widen _

theorem extr (dst x : BitVec 5) (a : BitVec 6) :
    low (extrVal ⟨0#1,0#1,a,dst,x,x⟩ g) =
      (BitVec.append (IsaWitness.Release.Export.KitL1.rd32G x g) (IsaWitness.Release.Export.KitL1.rd32G x g)).extractLsb' a.toNat 32 :=
  low_widen _

theorem read64 (r : BitVec 5) (h : r.toNat < 31) : IsaWitness.Release.Export.KitL1.rd64G r g = g[r.toNat] := by
  simp only [IsaWitness.Release.Export.KitL1.rd64G, Nat.ne_of_lt h, ↓reduceIte, Vector.getElem?_eq_getElem h]
  rfl

theorem xorWord (dst x y : BitVec 5) :
    low (LogicalShift.result .LogicalOp_EOR false ⟨0#1,dst,x,y,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd32G x g ^^^ IsaWitness.Release.Export.KitL1.rd32G y g := by
  change low ((IsaWitness.Release.Export.KitL1.rd32G x g ^^^ (IsaWitness.Release.Export.KitL1.rd32G y g <<< (0 : Nat))).setWidth 64) = _
  rw [low_widen, BitVec.shiftLeft_zero]

theorem andWord (dst x y : BitVec 5) :
    low (LogicalShift.result .LogicalOp_AND false ⟨0#1,dst,x,y,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd32G x g &&& IsaWitness.Release.Export.KitL1.rd32G y g := by
  change low ((IsaWitness.Release.Export.KitL1.rd32G x g &&& (IsaWitness.Release.Export.KitL1.rd32G y g <<< (0 : Nat))).setWidth 64) = _
  rw [low_widen, BitVec.shiftLeft_zero]

theorem orWord (dst x y : BitVec 5) :
    low (LogicalShift.result .LogicalOp_ORR false ⟨0#1,dst,x,y,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd32G x g ||| IsaWitness.Release.Export.KitL1.rd32G y g := by
  change low ((IsaWitness.Release.Export.KitL1.rd32G x g ||| (IsaWitness.Release.Export.KitL1.rd32G y g <<< (0 : Nat))).setWidth 64) = _
  rw [low_widen, BitVec.shiftLeft_zero]

theorem andNot (dst x y : BitVec 5) :
    low (LogicalShift.result .LogicalOp_AND true ⟨0#1,dst,x,y,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd32G x g &&& ~~~(IsaWitness.Release.Export.KitL1.rd32G y g) := by
  change low ((IsaWitness.Release.Export.KitL1.rd32G x g &&& ~~~ (IsaWitness.Release.Export.KitL1.rd32G y g <<< (0 : Nat))).setWidth 64) = _
  rw [low_widen, BitVec.shiftLeft_zero]

end CertiFFI.Card.Walk.WordResult
end
