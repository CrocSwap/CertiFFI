/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SettingValue.Statement
import CertiFFI.Card.Tests.JointClaim.SettingValue.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.CompareValue
/-! What the premises say in the words of this proof, and the frame: registers and memory between prologue and epilogue. -/
noncomputable section
namespace CertiFFI.Card.Tests.SettingValue
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Library
open IsaWitness.Release.Export.Entry.CallSafety.Claim.Library (Frame)
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
open Steps.setting_value

/-- The address in the BL, and the address of the BL. -/
abbrev strcmpPC : BitVec 64 := 0x10008880#64
abbrev callPC : BitVec 64 := 0x1000081c#64

/-- The text `xs` and its 0 byte stand at `p`, can be read, and lie apart from the 544 bytes of stack and from the library's memory `L`. -/
structure Str (L : BitVec 64 → Prop) (s : State) (p : BitVec 64) (xs : List (BitVec 8)) : Prop where
  nonzero : Library.C.NoZero xs
  some : p ≠ 0#64
  low : p.toNat + (xs ++ [0#8]).length ≤ 2^55
  read : ∀ i (h : i < (xs ++ [0#8]).length), ReadOK s (memory s) (p + BitVec.ofNat 64 i) 1 (xs ++ [0#8])[i]
  clear : ∀ i < (xs ++ [0#8]).length, ¬ Library.Stack 544 s (p + BitVec.ofNat 64 i) ∧ ¬ L (p + BitVec.ofNat 64 i)

/-- One entry of the list: the name pointer (not NULL), the data, and the text of the name without its 0 byte. -/
structure Item where
  ptr : BitVec 64
  data : BitVec 64
  text : List (BitVec 8)

def pick (name : List (BitVec 8)) : List Item → BitVec 64
  | [] => 0#64
  | e :: es => if e.text = name then e.data else pick name es

/-- The bytes of the list that may be looked at: the entries and the first pointer of the terminating entry. Nothing behind. -/
def ListBytes (list : BitVec 64) (es : List Item) : BitVec 64 → Prop := InFootX list (16 * es.length + 8)

structure Listed (L : BitVec 64 → Prop) (s : State) (list : BitVec 64) (es : List Item) : Prop where
  low : list.toNat + 16 * es.length + 8 ≤ 2^55
  aligned : list.toNat % 8 = 0
  name : ∀ i (h : i < es.length), ReadOK s (memory s) (list + BitVec.ofNat 64 (16 * i)) 8 es[i].ptr
  data : ∀ i (h : i < es.length), ReadOK s (memory s) (list + BitVec.ofNat 64 (16 * i + 8)) 8 es[i].data
  nonnull : ∀ i (h : i < es.length), es[i].ptr ≠ 0#64
  last : ReadOK s (memory s) (list + BitVec.ofNat 64 (16 * es.length)) 8 (0#64 : BitVec 64)
  apart : ∀ q, ListBytes list es q → ¬ Library.Stack 544 s q ∧ ¬ L q

/-- What the premises of the claim say, in the words of this proof. `P`: the bytes that our own steps may touch. -/
structure Given (L P : BitVec 64 → Prop) (E : Env) (s : State) (es : List Item) (name : List (BitVec 8)) : Prop where
  stack : StackGiven (32 + 512) E s
  frame : ∀ q, Frame 32 s q → P q
  bytes : ∀ q, ListBytes s.regs.gpr[0] es q → P q
  away : ∀ q, Frame 32 s q → ¬ L q
  list : Listed L s s.regs.gpr[0] es
  texts : ∀ i (h : i < es.length), Str L s es[i].ptr es[i].text
  name : Str L s s.regs.gpr[1] name

/-! ## 2. Small facts -/

theorem moveRead {s : State} {V : Bytes} {a : BitVec 64} {n : Nat} {d : BitVec (n * 8)}
    (h : ReadOK s (memory s) a n d) (eq : ∀ j < n, V (a + BitVec.ofNat 64 j) = memory s (a + BitVec.ofNat 64 j)) : ReadOK s V a n d :=
  ⟨fun j hj => (eq j hj).trans (h.bytes j hj), h.normal, h.low⟩

theorem spanMono {P Q : BitVec 64 → Prop} {a : BitVec 64} {n al : Nat} (h : SpanAt P a n al) (imp : ∀ q, P q → Q q) : SpanAt Q a n al :=
  ⟨h.low, h.aligned, fun i hi => imp _ (h.covers i hi)⟩

/-- A span of 8 bytes inside the list. -/
theorem listSpan {L P : BitVec 64 → Prop} {s : State} {es : List Item} (h : Listed L s s.regs.gpr[0] es) (into : ∀ q, ListBytes s.regs.gpr[0] es q → P q) (off : Nat) (fit : off + 8 ≤ 16 * es.length + 8) (al : off % 8 = 0) :
    SpanAt P (s.regs.gpr[0] + BitVec.ofNat 64 off) 8 8 := by
  have low := h.low
  have aligned := h.aligned
  refine ⟨?_, ?_, fun i hi => into _ ⟨off + i, by omega, ?_⟩⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem listByte {s : State} {es : List Item} (off : Nat) (fit : off + 8 ≤ 16 * es.length + 8) (j : Nat) (hj : j < 8) :
    ListBytes s.regs.gpr[0] es (s.regs.gpr[0] + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
  ⟨off + j, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem step16 (p : BitVec 64) (k : Nat) : p + BitVec.ofNat 64 (16 * k) + BitVec.ofInt 64 16 = p + BitVec.ofNat 64 (16 * (k + 1)) := by
  rw [BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  rfl

theorem step8 (p : BitVec 64) (k : Nat) : p + BitVec.ofNat 64 (16 * k) + BitVec.ofInt 64 8 = p + BitVec.ofNat 64 (16 * k + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]
  rfl

theorem pick_drop (name : List (BitVec 8)) (es : List Item) (k : Nat) (h : k < es.length) :
    pick name (es.drop k) = if es[k].text = name then es[k].data else pick name (es.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

/-! ## 3. The frame -/

/-- What holds of registers and memory between the prologue and the epilogue. x20 is set later, by instruction 6. -/
structure Framed (L : BitVec 64 → Prop) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32
  high : ∀ j (h : j < 31), 21 ≤ j → j ≠ 29 → j ≠ 30 → w.g[j] = s.regs.gpr[j]
  mem : ∀ q, ¬ Library.Stack 544 s q → ¬ L q → w.V q = memory s q
  s29 : Saved.Spill w.V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  s30 : Saved.Spill w.V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  s19 : Saved.Spill w.V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  s20 : Saved.Spill w.V ((s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 24) 8 s.regs.gpr[20]

/-- The first store changes no register but the stack pointer. -/
theorem stored (t : StateSnap) : (path1.after0 image t).g = t.g := by
  cases t; rfl

/-- Instructions 0 to 3: the conditions of their accesses, and the state behind them. -/
theorem prologue (L P : BitVec 64 → Prop) (E : Env) (s : State) (stack : StackGiven (32 + 512) E s) (into : ∀ q, Frame 32 s q → P q)
    (t : StateSnap) (tsp : t.sp = s.regs.SP_EL0) (tg : t.g = s.regs.gpr) (tV : t.V = memory s) :
    SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16 16 ∧
    stackOK t.sp 31 ∧
    WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16 ∧
    SpanAt P ((path1.after1 image t).sp + BitVec.ofInt 64 (16)) 16 8 ∧
    stackOK (path1.after1 image t).sp 31 ∧
    WriteNormalOK E s ((path1.after1 image t).sp + BitVec.ofInt 64 (16)) 16 ∧
    Framed L s (path1.after3 image t) ∧
    (path1.after3 image t).g[0] = s.regs.gpr[0] ∧
    (path1.after3 image t).g[1] = s.regs.gpr[1] ∧
    (path1.after3 image t).g[19] = s.regs.gpr[0] := by
  have grant : ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32 := StackGiven.frame (F := 32) (room := 512) stack (by decide) (by decide)
  have sp0 : t.sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 32 := tsp.trans (FrameSlots.top _ _)
  have loc0 : t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 :=
    FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc0
  have stack0 : stackOK t.sp 31 := FrameSlots.aligned grant 2 (by decide) sp0
  have sp1 : (path1.after1 image t).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 := loc0
  have loc2 : (path1.after1 image t).sp + BitVec.ofInt 64 16 = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 16 :=
    FrameSlots.move sp1 (by decide +kernel)
  have acc2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) loc2
  have stack2 : stackOK (path1.after1 image t).sp 31 := FrameSlots.aligned grant 0 (by decide) sp1
  have g1 : ∀ j (hj : j < 31), j ≠ 29 → (path1.after1 image t).g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change ((path1.after0 image t).g.setIfInBounds 29 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    simp only [stored, tg]
  have g3 : (path1.after3 image t).g = (path1.after1 image t).g.setIfInBounds 19 s.regs.gpr[0] :=
    congrArg (fun z => (path1.after1 image t).g.setIfInBounds 19 z)
      ((show _ = (path1.after2 image t).g[0] from Transfer.copyX _ 0 19 (by decide)).trans (g1 0 (by decide) (by decide)))
  have kept3 : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 19 → (path1.after3 image t).g[j] = s.regs.gpr[j] := by
    intro j hj a b
    rw [g3]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact g1 j hj a
  have pair := FrameSlots.storePair (V := t.V) ((Versions.storeReg t.g 29 (by decide)).trans (show t.g[29] = s.regs.gpr[29] by simp only [tg]))
    ((Versions.storeReg t.g 30 (by decide)).trans (show t.g[30] = s.regs.gpr[30] by simp only [tg])) loc0
  have view1 : (path1.after1 image t).V = patch t.V (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16
      (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr t.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr t.g))).extractLsb' (8 * j) 8) := rfl
  have view : (path1.after3 image t).V = patch (path1.after1 image t).V ((path1.after1 image t).sp + BitVec.ofInt 64 16) 16
      (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr (path1.after1 image t).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (KitL1.onGpr (path1.after1 image t).g))).extractLsb' (8 * j) 8) := rfl
  have pair2 := FrameSlots.storePair (V := (path1.after1 image t).V)
    ((Versions.storeReg (path1.after1 image t).g 19 (by decide)).trans (g1 19 (by decide) (by decide)))
    ((Versions.storeReg (path1.after1 image t).g 20 (by decide)).trans (g1 20 (by decide) (by decide))) loc2
  have mem0 : Versions.Effect t.V t.V (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32 := fun _ _ => rfl
  have mem : Versions.Effect (memory s) (path1.after3 image t).V (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32 := by
    rw [view, view1, ← tV]; exact FrameSlots.effect (FrameSlots.effect mem0 (by decide) (by decide) loc0 _) (by decide) (by decide) loc2 _
  refine ⟨spanMono acc0.1 (fun _ h => into _ h), stack0, acc0.2, spanMono acc2.1 (fun _ h => into _ h), stack2, acc2.2, ?_, ?_, ?_, ?_⟩
  · refine ⟨sp1.trans (BitVec.add_zero _), fun j hj ge a b => kept3 j hj a (by omega), fun q far _ => ?_, ?_, ?_, ?_, ?_⟩
    · exact outside_frame (F := 32) (room := 512) mem q far
    · rw [view, view1]; exact FrameSlots.carry pair.1 (by decide) (by decide) loc2 _
    · rw [view, view1]; exact FrameSlots.carry pair.2 (by decide) (by decide) loc2 _
    · rw [view]; exact pair2.1
    · rw [view]; exact pair2.2
  · exact kept3 0 (by decide) (by decide) (by decide)
  · exact kept3 1 (by decide) (by decide) (by decide)
  · rw [g3]; simp

/-- The conditions of the two `ldp` of the epilogue. -/
theorem epilogue (L P : BitVec 64 → Prop) (E : Env) (s : State) (stack : StackGiven (32 + 512) E s) (into : ∀ q, Frame 32 s q → P q) (w : StateSnap) (f : Framed L s w) :
    SpanAt P (w.sp + BitVec.ofInt 64 (16)) 16 8 ∧ stackOK w.sp 31 ∧
    ReadOK s w.V (w.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 s.regs.gpr[19] s.regs.gpr[20]) ∧
    SpanAt P w.sp 16 8 ∧
    ReadOK s w.V w.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 s.regs.gpr[29] s.regs.gpr[30]) := by
  have grant : ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32 := StackGiven.frame (F := 32) (room := 512) stack (by decide) (by decide)
  have sp0 : w.sp = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 0 := f.sp.trans (BitVec.add_zero _).symm
  have loc : w.sp + BitVec.ofInt 64 16 = (s.regs.SP_EL0 - BitVec.ofNat 64 32) + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
  have a := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) loc
  have b := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp0
  exact ⟨spanMono a.1 (fun _ h => into _ h), FrameSlots.aligned grant 0 (by decide) sp0,
    FrameSlots.readPair grant (by decide) loc f.s19 f.s20, spanMono b.1 (fun _ h => into _ h),
    FrameSlots.readPair grant (by decide) sp0 f.s29 f.s30⟩

/-- Behind the epilogue: x0 is as before it, x19 to x30 are those of the entry. -/
theorem restored {L : BitVec 64 → Prop} (s : State) (w : StateSnap) (f : Framed L s w) (g : Vector (BitVec 64) 31) (r : BitVec 64)
    (x0 : g[0] = r) (same : ∀ j (h : j < 31), 20 ≤ j → g[j] = w.g[j]) :
    let out := (((g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 20 s.regs.gpr[20]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]
    out[0] = r ∧ out[30] = s.regs.gpr[30] ∧ Kept 19 s out := by
  refine ⟨by simp [x0], by simp, fun j hj ge => ?_⟩
  by_cases e30 : j = 30
  · subst e30; simp
  by_cases e29 : j = 29
  · subst e29; simp
  by_cases e20 : j = 20
  · subst e20; simp
  by_cases e19 : j = 19
  · subst e19; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  rw [same j hj (by omega)]
  exact f.high j hj (by omega) e29 e30

end CertiFFI.Card.Tests.SettingValue
end
