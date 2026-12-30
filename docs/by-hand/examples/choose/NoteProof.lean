/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.note
import OpenDoor.note.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.JointCallBlocks
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.LoopScalar
/-! `note(x)` puts x into the variable `last` and answers 0 or 1. Which of the two the claim doesn't say: its model allows two ends, though the code always answers the lowest bit of x. -/
noncomputable section
namespace OpenDoor.note
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.note

/-- The variable `last`: one number of 8 bytes, which the function changes. -/
abbrev last : Variable := ⟨"last", 0x10091988, 8, [⟨0, 8, 1, []⟩], true⟩
abbrev header : Header := { code := fun _ => code, vars := [last], free18 := false, kept := 2, answer := .bits 0 0 64 }
/-- The end with this answer; `last` then holds the argument. -/
abbrev answers (c : header.Seen) (r : BitVec 64) : End header := .returns ⟨r, (), ⟨(), (), ((#v[c.x 0], ()), ()), (), (), ()⟩, []⟩
/-- TWO ENDS are allowed for every call. -/
def value (c : header.Seen) (_ : header.Held) (e : End header) : Prop := e = answers c 0#64 ∨ e = answers c 1#64

/-- The address in x1 after ADRP, with the offset of the store. -/
theorem pageValue (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨1, 36, 1⟩) (snapRegs (site image 1) g sp 0#4) = 0x10091000#64 :=
  (show _ = Sail.BitVec.updateSubrange (site image 1) 11 0 0#12 + AddressRelative.displacement true (AddressRelative.Adrp.operands ⟨1, 36, 1⟩) from rfl).trans (by decide +kernel)
theorem lastAt (t : StateSnap) : baseOf (path0.after1 image t).g (path0.after1 image t).sp 1 + BitVec.ofInt 64 2440 = last.start 0 := by
  change (((path0.after0 image t).g.setIfInBounds 1 _)[1] : BitVec 64) + _ = _
  rw [Vector.getElem_setIfInBounds_self]
  refine (congrArg (· + BitVec.ofInt 64 2440) (pageValue _ _)).trans ?_
  decide +kernel
/-- sub sp, sp, #16 and add sp, sp, #16 -/
theorem spDown (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    (KitL1.addSubImmU true (⟨1, 31, 31, 16, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).1 = sp - BitVec.ofNat 64 16 := by
  rw [KitL1.addSubImmU_val64 _ _ _ rfl]; rfl
theorem spUp (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    (KitL1.addSubImmU false (⟨1, 31, 31, 16, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).1 = sp + BitVec.ofNat 64 16 := by
  rw [KitL1.addSubImmU_val64 _ _ _ rfl]; rfl
/-- and x0, x0, #1 -/
theorem maskValue (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 0#5
      ((LogicalImm.masks (⟨1, 1, 0, 0, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 = g[0] &&& 1#64 := by
  rw [show Eq (α := BitVec 64) ((LogicalImm.masks (⟨1, 1, 0, 0, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 1#64 by
    apply BitVec.eq_of_toNat_eq; decide +kernel] <;> rfl
theorem lowest (x : BitVec 64) : x &&& 1#64 = 0#64 ∨ x &&& 1#64 = 1#64 := by
  have h : (x &&& 1#64).toNat = x.toNat % 2 := by rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  rcases Nat.mod_two_eq_zero_or_one x.toNat with e | e
  · exact .inl (BitVec.eq_of_toNat_eq (h.trans e))
  · exact .inr (BitVec.eq_of_toNat_eq (h.trans e))

theorem works : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 16) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem n ours all
  show E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → _
  intro low link
  have l : Loaded image plan E := loaded
  obtain ⟨_, _, _, given, _, lent, apart, _, _, _, _⟩ := prem
  obtain ⟨_, _, _, _, _, _, _, _, vars, _⟩ := given
  obtain ⟨var, _⟩ := vars
  have stack : StackGiven (16 + 0) E s := lent (show (16 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have stackArea : (⟨true, below s 16, 16⟩ : Area) ∈ header.allAreas 0 s hid 16 m ++ header.errnoArea own := List.mem_cons_self ..
  have lastArea : (⟨true, last.start 0, 8⟩ : Area) ∈ header.allAreas 0 s hid 16 m ++ header.errnoArea own := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have x0 : (initial s).g[0] = s.regs.gpr[0] := rfl
  let b := s.regs.SP_EL0 - BitVec.ofNat 64 16
  have wideS : ∀ {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX b 16) p n a →
      CertiFFI.Card.Interrupt.SpanAt (InAreas (header.allAreas 0 s hid 16 m ++ header.errnoArea own)) p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, stackArea, h.covers i hi⟩⟩
  have at2 := lastAt (initial s)
  have span2 : CertiFFI.Card.Interrupt.SpanAt (InAreas (header.allAreas 0 s hid 16 m ++ header.errnoArea own)) (last.start 0) 8 8 :=
    ⟨by decide, by decide, fun i hi => ⟨_, lastArea, i, hi, rfl⟩⟩
  have right2 : WriteNormalOK E s (last.start 0) 8 := (var.write rfl).writeNormalOK
  -- the stack slot
  have spA : (path0.after2 image (initial s)).sp = b + BitVec.ofNat 64 0 := by
    exact (spDown _ _ _).trans (BitVec.add_zero _).symm
  have loc : baseOf (path0.after2 image (initial s)).g (path0.after2 image (initial s)).sp 31 + BitVec.ofInt 64 8 = b + BitVec.ofNat 64 8 := FrameSlots.move spA (by decide +kernel)
  have acc := FrameSlots.grantAt grant 8 8 8 (by decide) (by decide) (by decide) loc
  have al := FrameSlots.aligned grant 0 (by decide) spA
  have arg0 : (path0.after2 image (initial s)).g[(0#5 : BitVec 5).toNat] = s.regs.gpr[0] := by
    change (s.regs.gpr.setIfInBounds 1 _)[0] = _
    exact Vector.getElem_setIfInBounds_ne _ (by decide)
  have slot := FrameSlots.storeWord (V := (path0.after2 image (initial s)).V) (x := s.regs.gpr[0]) ((Versions.storeReg (path0.after2 image (initial s)).g 0 (by decide)).trans arg0) loc
  obtain ⟨u, path, here, snap, log⟩ := path0.body l good det s _ (initial s) s.regs.gpr[0] (at2 ▸ span2) (at2 ▸ right2) (wideS acc.1) acc.2 al
    (wideS acc.1) (FrameSlots.readWord grant (by decide) loc slot) al s start (startSnap s)
  let o := path0.out image (initial s) s.regs.gpr[0]
  have regs : o.g = ((s.regs.gpr.setIfInBounds 1 0x10091000#64).setIfInBounds 0 s.regs.gpr[0]).setIfInBounds 0 (s.regs.gpr[0] &&& 1#64) := by
    have w1 : (path0.after1 image (initial s)).g = s.regs.gpr.setIfInBounds 1 0x10091000#64 := congrArg (fun z => s.regs.gpr.setIfInBounds 1 z) (pageValue _ _)
    have w4 : (path0.after5 image (initial s) s.regs.gpr[0]).g = (s.regs.gpr.setIfInBounds 1 0x10091000#64).setIfInBounds 0 s.regs.gpr[0] := by
      change (path0.after1 image (initial s)).g.setIfInBounds 0 _ = _
      rw [w1, Transfer.loadX]
    change (path0.after5 image (initial s) s.regs.gpr[0]).g.setIfInBounds 0 _ = _
    rw [maskValue, w4, Vector.getElem_setIfInBounds_self]
  have spEnd : o.sp = s.regs.SP_EL0 := by
    refine (spUp _ _ _).trans ?_
    change (path0.after2 image (initial s)).sp + _ = _
    rw [spA, BitVec.add_zero]
    exact BitVec.sub_add_cancel _ _
  -- memory: first `last`, then the stack slot
  let V1 := (path0.after2 image (initial s)).V
  have store1 : V1 = patch (memory s) (last.start 0) 8 (fun j => (s.regs.gpr[0]).extractLsb' (8 * j) 8) := by
    change patch (memory s) (baseOf (path0.after1 image (initial s)).g (path0.after1 image (initial s)).sp 1 + BitVec.ofInt 64 2440) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 0 (KitL1.onGpr (path0.after1 image (initial s)).g))).extractLsb' (8 * j) 8) = _
    rw [at2, Versions.storeReg _ 0 (by decide), KitLoad.castWidth_same]
    exact congrArg (fun x : BitVec 64 => patch (memory s) (last.start 0) 8 (fun j => x.extractLsb' (8 * j) 8)) arg0
  have eff1 : Versions.Effect (memory s) V1 (last.start 0) 8 := by rw [store1]; exact Versions.Effect.ofPatch _ _ 8 _
  have eff2 : Versions.Effect V1 o.V b 16 := by
    have e := FrameSlots.effect (V := (path0.after2 image (initial s)).V) (U := (path0.after2 image (initial s)).V) (j := 8) (size := 8) (n := 16) (fun _ _ => rfl) (by decide) (by decide) loc
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 0 (KitL1.onGpr (path0.after2 image (initial s)).g))).extractLsb' (8 * j) 8)
    exact e
  have sep : ∀ q, Claim.bytes (below s 16) 16 q → ¬ Claim.bytes (last.start 0) 8 q := fun q x y =>
    CertiFFI.Card.Entry.CallSafety.PathCall.apart_bytes apart (i := 0) (j := 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (by decide) (.inl rfl) x y
  have away : ∀ {p : BitVec 64} {n : Nat} {U W : CertiFFI.Card.Walk.Bytes}, Versions.Effect U W p n → ∀ q, ¬ Claim.bytes p n q → W q = U q := by
    intro p n U W e q far
    refine e q (Nat.le_of_not_lt fun lt => far ⟨_, lt, ?_⟩)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have word1 : Versions.wordView V1 (last.start 0) 8 s.regs.gpr[0] := by
    rw [store1]
    exact Versions.wordView.ofPatch (memory s) (last.start 0) 8 s.regs.gpr[0] (by decide)
  have word2 : Versions.wordView o.V (last.start 0) 8 s.regs.gpr[0] :=
    word1.carry fun i hi => away eff2 _ fun h => sep _ h ⟨i, hi, rfl⟩
  have others : ∀ q, (∀ a ∈ header.allAreas 0 s hid 16 m ++ header.errnoArea own, a.written = true → ¬ Claim.bytes a.start a.size q) → o.V q = memory s q := fun q far =>
    (away eff2 q (far _ stackArea rfl)).trans (away eff1 q (far _ lastArea rfl))
  obtain ⟨t, ran, log', stop, holds⟩ := Finish.atRet (i := 7) (out := o) l good det (by decide +kernel) path here snap log low link
    (by rw [regs]; simp) (Q := fun t => atSnap s o t) (fun _ h => h) rfl
  refine ⟨8, t, ran, log', stop, nofun, ?_⟩
  have keeps : ∀ j (hj : j < 31), 2 ≤ j → o.g[j] = s.regs.gpr[j] := fun j hj ge => by
    rw [regs]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have fin : ∀ r, s.regs.gpr[0] &&& 1#64 = r → header.Holds 0 s own m 16 (header.allAreas 0 s hid 16 m ++ header.errnoArea own) [] [] t (answers (header.seen s []) r) := by
    intro r e
    refine ⟨o.g, o.V, rfl, ⟨holds.1, holds.2.1, holds.2.2.1.trans spEnd, trivial, holds.2.2.2.2⟩, keeps, by simp [AllPoint], ?_, nofun, trivial, trivial, others, trivial, trivial, ⟨⟨?_, ?_⟩, trivial⟩, trivial, trivial, trivial⟩
    · change reg 64 o.g 0 = r
      rw [regs, ← e]; simp [reg]
    · refine ⟨fun i hi => ?_, trivial⟩
      have : i = 0 := Nat.lt_one_iff.mp hi
      subst this
      exact word2
    · intro j hj no
      exact absurd ⟨_, List.mem_cons_self .., Nat.zero_le _, hj⟩ no
  rcases lowest s.regs.gpr[0] with e | e
  · exact ⟨_, .inl rfl, nofun, fin _ e⟩
  · exact ⟨_, .inr rfl, nofun, fin _ e⟩

end OpenDoor.note
