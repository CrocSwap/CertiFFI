/- SPDX-License-Identifier: Apache-2.0 -/
/- The end state of single steps in plain words, one line for each frequent kind.
   pick5: cmp x0,x1 ; add x1,x1,#5 ; mov x2,#7 ; csel x0,x1,x2,lo      keep5: mov x2,x0 ; str x1,[x2,#8] -/
module
public import OpenDoor.pick5.Paths
public import OpenDoor.keep5.Paths
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.StoreMapValue

@[expose] public section

open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
namespace Kinds
/-- Register number 31 is no register here: writing to it changes nothing. -/
theorem noWrite (g : Vector (BitVec 64) 31) (v : BitVec 64) : g.setIfInBounds 31 v = g := by
  ext i hi
  rw [Vector.getElem_setIfInBounds_ne hi (by omega)]

section
open OpenDoor.pick5 OpenDoor.pick5.Steps.pick5
variable (img : Image) (t : StateSnap)

/-- `cmp x0, x1`: no register changes; the flags are those of x0 - x1. -/
theorem cmp : (path0.out img t).g = t.g ∧ (path0.out img t).fl = some (FlagValue.arithmetic true t.g[0] t.g[1]) := by
  have a : KitL1.rd64G 0 t.g = t.g[0] := WordResult.read64 t.g 0 (by decide)
  have b : KitL1.rd64G 1 t.g = t.g[1] := WordResult.read64 t.g 1 (by decide)
  constructor
  · exact noWrite t.g _
  · change some (FlagValue.arithmetic true (KitL1.rd64G 0 t.g) (KitL1.rd64G 1 t.g <<< (0 : Nat))) = _
    rw [BitVec.shiftLeft_zero, a, b]

/-- `add x1, x1, #5` -/
theorem addImm : (path1.out img t).g = t.g.setIfInBounds 1 (t.g[1] + 5#64) :=
  congrArg (t.g.setIfInBounds 1) (Transfer.addImm (g := t.g) (pc := site img 1) (sp := t.sp) 1 1 5 (by decide))

/-- `mov x2, #7` -/
theorem movz : (path2.out img t).g = t.g.setIfInBounds 2 7#64 :=
  congrArg (t.g.setIfInBounds 2) (by
    -- MOVZ reads no register, so the number is the same for registers that are all 0.
    change KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 7, 0⟩ (Vector.replicate 31 0) = 7#64
    decide +kernel)

/-- `csel x0, x1, x2, lo` behind `cmp a, b`: x0 = x1 if a < b, else x2. -/
theorem csel (a b : BitVec 64) (fl : t.fl = some (FlagValue.arithmetic true a b)) :
    (path3.out img t).g = t.g.setIfInBounds 0 (if a < b then t.g[1] else t.g[2]) := by
  refine congrArg (t.g.setIfInBounds 0) ((FlagValue.select_eq t.g _ _ _ _ _ _).trans ?_)
  rw [fl]
  exact CompareValue.cselX (CompareValue.sub_lo (.inr rfl) a b) _ _
end
section
open OpenDoor.keep5 OpenDoor.keep5.Steps.keep5
variable (img : Image) (t : StateSnap)

/-- `mov x2, x0` -/
theorem mov : (path0.out img t).g = t.g.setIfInBounds 2 t.g[0] :=
  congrArg (t.g.setIfInBounds 2) (Transfer.copyX (g := t.g) 0 2 (by decide))

/-- `str x1, [x2, #8]`: no register changes; the 8 bytes at x2 + 8 are those of x1. -/
theorem str : (path1.out img t).g = t.g ∧
    (path1.out img t).V = patch t.V (t.g[2] + 8#64) 8 (fun j => t.g[1].extractLsb' (8 * j) 8) :=
  ⟨rfl, rfl⟩
end
end Kinds
#print axioms Kinds.cmp
#print axioms Kinds.addImm
#print axioms Kinds.movz
#print axioms Kinds.csel
#print axioms Kinds.mov
#print axioms Kinds.str
