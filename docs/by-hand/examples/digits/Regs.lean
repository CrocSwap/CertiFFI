/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.digits.Goal
import OpenDoor.digits.Paths
import CertiFFI.Card.Entry.CallSafety.LocalIndex

noncomputable section
namespace OpenDoor.digits
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Claim.Memory Joint Steps.digits
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

abbrev W := BitVec 64
def StepsTo (plan : AccessPlan) (E : Env) (s : State) (scope : W → Prop)
    (pc : W) (t : StateSnap) : Prop :=
  ∃ n u, Run E n s u ∧ At E pc u ∧ atSnap s t u ∧ Recorded plan E scope n s u

variable {plan : AccessPlan} {E : Env} {s : State} {P : W → Prop} {pc nextPC : W} {t u : StateSnap} {n : Nat}

theorem StepsTo.step (h : StepsTo plan E s P pc t)
    (path : RecordedContractN plan E P n pc nextPC (atSnap s t) (atSnap s u)) :
    StepsTo plan E s P nextPC u := by
  obtain ⟨k, v, moved, here, snap, log⟩ := h
  obtain ⟨w, r, there, result, trace⟩ := path v here snap
  exact ⟨k + n, w, moved.append r, there, result, log.append trace⟩

abbrev G := Vector W 31
abbrev B := BitVec 8
abbrev Dig := List B
abbrev digit (x : W) : B := BitVec.ofNat 8 (48 + x.toNat % 8)
abbrev stage (t : StateSnap) := path1.after10 image t
abbrev more (t : StateSnap) := path1.out image t
abbrev back (t : StateSnap) := path2.out image t
abbrev fetch (t : StateSnap) := path3.after18 image t
abbrev save (t : StateSnap) (d : B) := path3.after19 image t d
abbrev nextS (t : StateSnap) (d : B) := path3.out image t d
abbrev finishS (t : StateSnap) (d : B) := path4.out image t d
abbrev datum (g : G) (r : BitVec 5) :=
  Sail.BitVec.castWidth (m := 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 r (KitL1.onGpr g))

theorem dataEq (g : G) (r : BitVec 5) (h : r.toNat < 31) :
    datum g r = (g[r.toNat]).setWidth 8 := by
  simp only [datum, IsaWitness.Forms.Impl.LdstKit.storeData, Nat.ne_of_lt h, ↓reduceIte,
    KitL1.onGpr, Vector.getElem?_eq_getElem h, Option.getD_some]
  rw [BitVec.setWidth_eq_extractLsb' (by decide)]
  rfl

theorem mask (g : G) :
    Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 1#5
      ((LogicalImm.masks (⟨0,0,0,2,1,2⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 =
      (BitVec.ofNat 32 (g[1].toNat % 8)).setWidth 64 := by
  rw [show Eq (α := BitVec 32)
    ((LogicalImm.masks (⟨0,0,0,2,1,2⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 7#32 by
    apply BitVec.eq_of_toNat_eq; decide +kernel]
  change ((g[1].setWidth 32) &&& 7#32).setWidth 64 = _
  apply congrArg (BitVec.setWidth 64)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (g[1].toNat % 2^32) &&& (2^3 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

theorem shr (g : G) :
    KitL1.bitfieldG false true ⟨1,1,3,63,1,1⟩
      ((Bitfield.masks ⟨1,1,3,63,1,1⟩).get (by decide +kernel)).1
      ((Bitfield.masks ⟨1,1,3,63,1,1⟩).get (by decide +kernel)).2 g = g[1] >>> 3 :=
  Scalar.lsrX g 1 1 3 _ _ (by decide) (by apply BitVec.eq_of_toNat_eq; decide +kernel) (by apply BitVec.eq_of_toNat_eq; decide +kernel)

theorem cmpZero (pc sp : W) (g : G) :
    (KitL1.addSubImmU true ⟨1,31,1,0,0⟩ (snapRegs pc g sp 0#4)).2 =
      FlagValue.arithmetic true g[1] 0#64 := rfl

theorem checkLimit (pc sp : W) (g : G) (fl : BitVec 4) :
    compareU true true (Conditional.CcmpImm.operands ⟨1,19,1,0,2⟩) (snapRegs pc g sp fl) =
      if condHolds 1#4 fl then FlagValue.arithmetic true g[0] 19#64 else 2#4 := by
  rw [CompareValue.compare_eq]
  rfl

theorem test (x : W) (n : Nat) (hn : n ≤ 20) :
    condHolds 9#4 (if condHolds 1#4 (FlagValue.arithmetic true x 0#64) then
      FlagValue.arithmetic true (BitVec.ofNat 64 n) 19#64 else 2#4) = decide (x ≠ 0 ∧ n < 20) := by
  refine CompareValue.both (p := x ≠ 0) (q := n < 20)
    (CompareValue.sub_ne (.inr rfl) x 0#64) ?_ (by decide +kernel)
  rw [CompareValue.sub_ls (.inr rfl)]
  apply decide_eq_decide.mpr
  rw [BitVec.le_def, BitVec.toNat_ofNat]
  change _ ≤ 19 ↔ _
  omega

theorem subOne (pc sp : W) (g : G) :
    (KitL1.addSubImmU true ⟨1,6,6,1,0⟩ (snapRegs pc g sp 0#4)).1 = g[6] - 1#64 := by
  rw [KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

theorem invert (g : G) :
    (LogicalShift.result .LogicalOp_ORR true (LogicalShift.Orn.operands ⟨1,0,2,0,31,5⟩)
      (KitL1.onGpr g)).1 = ~~~g[2] := by
  change 0#64 ||| ~~~(KitL1.rd64G 2 g <<< (0 : Nat)) = _
  rw [BitVec.zero_or, BitVec.shiftLeft_zero, WordResult.read64 _ 2 (by decide)]
  rfl

theorem cmpCopy (g : G) :
    (AddSubShift.result true true ⟨1,0,2,0,4,31⟩ (KitL1.onGpr g)).2 =
      FlagValue.arithmetic true g[4] g[2] := by
  change FlagValue.arithmetic true (KitL1.rd64G 4 g) (KitL1.rd64G 2 g <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 _ 4 (by decide), WordResult.read64 _ 2 (by decide)]
  rfl

theorem copyG (g : G) (r d : BitVec 5) (h : r.toNat < 31) :
    g.setIfInBounds (LogicalShift.Orr.operands ⟨1,0,r,0,31,d⟩).Rd.toNat
      (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands ⟨1,0,r,0,31,d⟩)
        (KitL1.onGpr g)).1 = g.setIfInBounds d.toNat g[r.toNat] := by
  rw [Transfer.copyX _ r d h]
  rfl

theorem ASCII (x : W) :
    ((BitVec.ofNat 32 (x.toNat % 8) + 48#32).setWidth 64).setWidth 8 = digit x := by
  apply BitVec.eq_of_toNat_eq
  simp only [digit, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem snapG (g : G) (p : W) (fl : Option (BitVec 4)) (V) :
    (StateSnap.mk g p fl V).g = g := rfl

theorem regs0 (t : StateSnap) : (path0.after0 image t).g = t.g := snapG _ _ _ _

theorem down (t : StateSnap) : (path0.after0 image t).sp = t.sp - 32#64 := by
  dsimp only [path0.after0]
  rw [KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

theorem firstRegs (t : StateSnap) :
    (path0.out image t).g =
      ((t.g.setIfInBounds 6 t.g[0]).setIfInBounds 5 (t.sp - 32#64 + 8#64)).setIfInBounds 0 0#64 := by
  have one : (path0.after1 image t).g = t.g.setIfInBounds 6 t.g[0] := by
    dsimp only [path0.after1]
    rw [copyG _ 0 6 (by decide), regs0]
    rfl
  have two : (path0.after2 image t).g =
      (t.g.setIfInBounds 6 t.g[0]).setIfInBounds 5 (t.sp - 32#64 + 8#64) := by
    have sp : (path0.after1 image t).sp = t.sp - 32#64 := down t
    dsimp only [path0.after2]
    rw [Transfer.addSP, sp, one]
    rfl
  dsimp only [path0.out, path0.after3]
  rw [Transfer.zeroX, two]

abbrev ptrG (t : StateSnap) :=
  ((t.g.setIfInBounds 4 t.g[0]).setIfInBounds 0 (t.g[0] + 1#64)).setIfInBounds 3
    (t.g[5] + (t.g[0] + 1#64))

theorem ptrRegs (t : StateSnap) : (path1.after6 image t).g = ptrG t := by
  have a : (path1.after4 image t).g = t.g.setIfInBounds 4 t.g[0] :=
    copyG _ 0 4 (by decide)
  have b : (path1.after5 image t).g = (t.g.setIfInBounds 4 t.g[0]).setIfInBounds 0 (t.g[0] + 1#64) := by
    dsimp only [path1.after5]
    rw [Transfer.addImm _ _ _ 0 0 1 (by decide), a]
    simp
  dsimp only [path1.after6]
  rw [Scalar.addLslX _ 0 5 3 0 (by decide) (by decide), b]
  simp [ptrG]

abbrev digitG (t : StateSnap) :=
  ((ptrG t).setIfInBounds 2 ((BitVec.ofNat 32 (t.g[1].toNat % 8)).setWidth 64)).setIfInBounds 2
    ((BitVec.ofNat 32 (t.g[1].toNat % 8) + 48#32).setWidth 64)

theorem digitRegs (t : StateSnap) : (path1.after8 image t).g = digitG t := by
  have a : (path1.after7 image t).g =
      (ptrG t).setIfInBounds 2 ((BitVec.ofNat 32 (t.g[1].toNat % 8)).setWidth 64) := by
    dsimp only [path1.after7]
    rw [mask, ptrRegs]
    simp [ptrG]
  have b : (path1.after7 image t).g[2] = (BitVec.ofNat 32 (t.g[1].toNat % 8)).setWidth 64 := by
    rw [a]; simp
  dsimp only [path1.after8]
  rw [addImmW _ _ _ 2 2 48 (by decide) b, a]
  rfl

abbrev stageG (t : StateSnap) := (digitG t).setIfInBounds 1 (t.g[1] >>> 3)

theorem shifted (t : StateSnap) : (path1.after9 image t).g = stageG t := by
  dsimp only [path1.after9]
  rw [shr, digitRegs]
  simp [stageG, digitG, ptrG]

theorem stageRegs (t : StateSnap) : (stage t).g = stageG t := by
  dsimp only [stage, path1.after10]
  rw [set31, shifted]

theorem stageFlag (t : StateSnap) :
    (stage t).fl = some (FlagValue.arithmetic true (t.g[1] >>> 3) 0#64) := by
  dsimp only [stage, path1.after10]
  rw [cmpZero, shifted]
  simp [stageG]

theorem moreRegs (t : StateSnap) : (more t).g = stageG t := stageRegs t

theorem enterRegs (t : StateSnap) :
    (back t).g = ((stageG t).setIfInBounds 6 (t.g[6] - 1#64)).setIfInBounds 1 0#64 := by
  have h : (path2.after13 image t).g = stageG t := stageRegs t
  dsimp only [back, path2.out, path2.after15, path2.after14]
  rw [Transfer.zeroX, subOne, h]
  simp [stageG, digitG, ptrG]

theorem goOn (t : StateSnap) (n : Nat) (hn : n ≤ 20) (num : (stage t).g[0] = BitVec.ofNat 64 n) :
    ∃ fl, (path1.after12 image t).fl = some fl ∧
      condHolds 9 fl = decide (t.g[1] >>> 3 ≠ 0 ∧ n < 20) := by
  have h : (path1.after11 image t).fl = some (FlagValue.arithmetic true (t.g[1] >>> 3) 0#64) :=
    stageFlag t
  have z : (path1.after11 image t).g[0] = BitVec.ofNat 64 n := num
  dsimp only [path1.after12]
  rw [checkLimit, h, z]
  exact ⟨_, rfl, test _ _ hn⟩

abbrev fetchG (t : StateSnap) :=
  ((t.g.setIfInBounds 2 t.g[1]).setIfInBounds 1 (t.g[1] + 1#64)).setIfInBounds 5 (~~~t.g[1])

theorem fetchRegs (t : StateSnap) : (fetch t).g = fetchG t := by
  have a : (path3.after16 image t).g = t.g.setIfInBounds 2 t.g[1] := copyG _ 1 2 (by decide)
  have b : (path3.after17 image t).g = (t.g.setIfInBounds 2 t.g[1]).setIfInBounds 1 (t.g[1] + 1#64) := by
    dsimp only [path3.after17]
    rw [Transfer.addImm _ _ _ 1 1 1 (by decide), a]
    simp
  dsimp only [fetch, path3.after18]
  rw [invert, b]
  simp [fetchG] <;> rfl

theorem saveRegs (t : StateSnap) (d : B) :
    (save t d).g = (fetchG t).setIfInBounds 5 (d.setWidth 64) := by
  have a : (path3.after18 image t).g = fetchG t := fetchRegs t
  dsimp only [save, path3.after19]
  rw [Transfer.loadW _ (by decide), a]

theorem nextRegs (t : StateSnap) (d : B) : (nextS t d).g = (save t d).g := by
  dsimp only [nextS, path3.out, path3.after22, path3.after21, path3.after20, save]
  rw [set31]

theorem copyGuard (t : StateSnap) (d : B) :
    ∃ fl, (path3.after21 image t d).fl = some fl ∧ condHolds 1 fl = decide (t.g[4] ≠ t.g[1]) := by
  have a : (path3.after20 image t d).g = (fetchG t).setIfInBounds 5 (d.setWidth 64) := saveRegs t d
  dsimp only [path3.after21]
  rw [cmpCopy, a]
  refine ⟨_, rfl, ?_⟩
  change condHolds 1#4 _ = _
  rw [CompareValue.sub_ne (.inr rfl)]
  simp [fetchG]

theorem up (t : StateSnap) (d : B) : (finishS t d).sp = t.sp + 32#64 := by
  dsimp only [finishS, path4.out, path4.after23]
  rw [KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

end OpenDoor.digits
end
