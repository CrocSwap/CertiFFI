/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Certify
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Loop
public import CertiFFI.Card.Entry.CallSafety.LoopControl
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.ByteAccess
public import CertiFFI.Card.Entry.CallSafety.Finish
public import CertiFFI.Card.Entry.CallSafety.LoopEnd
public import CertiFFI.Card.Entry.CallSafety.LoopBranch
public import CertiFFI.Card.Entry.CallSafety.LoopArray
public import CertiFFI.Card.Entry.CallSafety.LoadPost
public import CertiFFI.Card.Entry.CallSafety.Return
public import CertiFFI.Card.Entry.CallSafety.SavePair

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.CopyText
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  copy_textPC : BitVec 64

def image : Image := ⟨0x10000140⟩

namespace Steps.copy_text

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 122, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .strU ⟨1, 4, 31, 21⟩
  | 4 => .orr ⟨1, 0, 0, 0, 31, 21⟩
  | 5 => .bl 27
  | 6 => .addImm ⟨1, 20, 0, 1, 0⟩
  | 7 => .orr ⟨1, 0, 20, 0, 31, 0⟩
  | 8 => .bl 44
  | 9 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 10 => .cbz ⟨1, 4, 0⟩
  | 11 => .orr ⟨1, 0, 20, 0, 31, 2⟩
  | 12 => .orr ⟨1, 0, 21, 0, 31, 1⟩
  | 13 => .bl 31
  | 14 => .ldrU ⟨1, 4, 31, 21⟩
  | 15 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 16 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 17 => .ldpPost ⟨1, 6, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 19
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xf90013f5, 0xaa0003f5, 0x9400001b, 0x91000414, 0xaa1403e0, 0x9400002c, 0xaa0003f3, 0xb4000080, 0xaa1403e2, 0xaa1503e1, 0x9400001f, 0xf94013f5, 0xaa1303e0, 0xa94153f3, 0xa8c37bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 3 then 8 else if i = 14 then 8 else if i = 16 then 8 else if i = 17 then 8 else 1
abbrev site (img : Image) := Layout.pc img.copy_textPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.copy_textPC listing width

def accessPlan := Layout.plan (fun _ => image.copy_textPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.copy_textPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.copy_text

end CertiFFI.Card.Tests.CopyText

namespace CertiFFI.Card.Tests.CopyText
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def initial (s : State) : StateSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, Translate.el0ReadByte? (seeReset s)⟩

theorem startSnap (s : State) : atSnap s (initial s) s :=
  ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩

end CertiFFI.Card.Tests.CopyText

namespace CertiFFI.Card.Tests.CopyText.Steps.copy_text
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000


abbrev checkedWords : List Nat := [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 14, 15, 16, 17]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(10, 14, 4#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge10 : Loop.edgeOK listing 10 14 4#19 = true :=
  List.all_eq_true.mp edges_ok (10, 14, 4#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 122, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g, (after1 img t).sp, (after1 img t).fl, patch (after1 img t).V ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g))).extractLsb' (8 * j) 8)⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  (⟨((after2 img t)).g, ((after2 img t)).sp, ((after2 img t)).fl, patch ((after2 img t)).V (((baseOf ((after2 img t)).g ((after2 img t)).sp 31 + BitVec.ofInt 64 (32)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (IsaWitness.Release.Export.KitL1.onGpr ((after2 img t)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after4 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after3 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 21⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 21⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after3 img t).g)).1, (after3 img t).sp, (after3 img t).fl, (after3 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after4 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩) 16)
    (span2 : SpanAt P ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack2 : stackOK (after1 img t).sp 31)
    (perm2 : WriteNormalOK E s ((after1 img t).sp + BitVec.ofInt 64 (16)) 16)
    (span3 : SpanAt P ((baseOf ((after2 img t)).g ((after2 img t)).sp 31 + BitVec.ofInt 64 (32))) 8 8)
    (perm3 : WriteNormalOK E s ((baseOf ((after2 img t)).g ((after2 img t)).sp 31 + BitVec.ofInt 64 (32))) 8)
    (stack3 : stackOK (after2 img t).sp 31) :
    RecordedContractN plan E P 5 (site img 0) (site img 5)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (span0 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩) 16 16)
      (stack0 : stackOK a.sp 31)
      (perm0 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 122, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem0Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩))
      ⟨1, 122, 30, 31, 29⟩ (l.code 0 (by decide)) (l.code 1 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack0 perm0.toWriteOK (beq_iff_eq.mpr span0.aligned)
    have mem0 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 122, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩))
      (l.planAt 0 (by decide)) det (l.code 0 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
      rfl stack0 (by decide) span0 perm0 mem0Timed
    obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t span0 stack0 perm0 u cur snap
  clear part0
  have part1 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step1 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v1,_,r1,a1,s1⟩ := step1 u cur snap
    have h1 := Recorded.noData (P := P) r1 det cur (op := listing.op 1)
      (l.code 1 (by decide)) (l.planAt 1 (by decide))
      (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
    exact ⟨v1,r1,a1,(by dsimp only [atSnap]; exact s1),h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t) v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  have part2 (a : StateSnap)
      (span2 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack2 : stackOK a.sp 31)
      (perm2 : WriteNormalOK E s (a.sp + BitVec.ofInt 64 (16)) 16) :
      RecordedContractN plan E P 1 (site img 2) (site img 3)
        (atSnap s a) (atSnap s (⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) := by
    intro u cur snap
    have mem2Timed := stepStpXHalfTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16)))
      ⟨1, 2, 20, 31, 19⟩ (l.code 2 (by decide)) (l.code 3 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl stack2 perm2 (beq_iff_eq.mpr span2.aligned)
    have mem2 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 2 (by decide)) det (l.code 2 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
      rfl stack2 (by decide) span2 perm2 mem2Timed
    obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 u cur snap
    exact ⟨v2,r2,a2,s2,h2⟩
  obtain ⟨v2,r2,a2,s2,h2⟩ := part2 (after1 img t) span2 stack2 perm2 v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear part2 run1 r2 log1 h2 a1 s1
  have part3 (a : StateSnap)
      (span3 : SpanAt P ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32))) 8 8)
      (perm3 : WriteNormalOK E s ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32))) 8)
      (stack3 : stackOK a.sp 31) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem3Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32)))) ⟨1,4,31,21⟩
      ((l).code 3 (by decide)) ((l).code 4 (by decide))
      (word_continues 3 (by decide)) (word_noRaise 3 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (stack3) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm3).toWriteOK (beq_iff_eq.mpr (span3).aligned)
    have mem3 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 31) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (32)) (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32))))
      ((l).planAt 3 (by decide)) (det) ((l).code 3 (by decide))
      (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) rfl
      (rfl) (stack3) (by decide) (span3) (perm3) mem3Timed
    obtain ⟨v3,r3,a3,s3,h3⟩ := mem3 u cur snap
    exact ⟨v3,r3,a3,s3,h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after2 img t) span3 perm3 stack3 v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear part3 run2 r3 log2 h3 a2 s2
  have part4 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 21⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 21⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step4 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 21⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v4,_,r4,a4,s4⟩ := step4 u cur snap
    have h4 := Recorded.noData (P := P) r4 det cur (op := listing.op 4)
      (l.code 4 (by decide)) (l.planAt 4 (by decide))
      (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
    exact ⟨v4,r4,a4,(by dsimp only [atSnap]; exact s4),h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after3 img t) v3 a3 s3
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear part4 run3 r4 log3 h4 a3 s3
  exact ⟨v4,run4,a4,s4,log4⟩

end path0

namespace path1
def after6 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 20 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 20, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 6) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩

def after7 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after6 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t).g)).1, (after6 img t).sp, (after6 img t).fl, (after6 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after7 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN plan E P 2 (site img 6) (site img 8)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part6 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 20 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 20, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 6) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step6 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 20, 0, 1, 0⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v6,_,r6,a6,s6⟩ := step6 u cur snap
    have h6 := Recorded.noData (P := P) r6 det cur (op := listing.op 6)
      (l.code 6 (by decide)) (l.planAt 6 (by decide))
      (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
    exact ⟨v6,r6,a6,(by dsimp only [atSnap]; exact s6),h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 t u cur snap
  clear part6
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step7 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 20, 0, 31, 0⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t) v6 a6 s6
  have run7 := r6.append r7
  have log7 := h6.append h7
  clear part7 r6 r7 h6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path1

namespace path2
def after9 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after10 (img : Image) (t : StateSnap) : StateSnap :=
  { (after9 img t) with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after10 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard10 : cbzIsZero 1 0 (after9 img t).g = true) :
    RecordedContractN plan E P 2 (site img 9) (site img 14)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part9 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step9 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 19⟩) (l.code 9 (by decide)) (l.code 10 (by decide)) (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v9,_,r9,a9,s9⟩ := step9 u cur snap
    have h9 := Recorded.noData (P := P) r9 det cur (op := listing.op 9)
      (l.code 9 (by decide)) (l.planAt 9 (by decide))
      (word_continues 9 (by decide)).ne (word_noRaise 9 (by decide)) rfl
    exact ⟨v9,r9,a9,(by dsimp only [atSnap]; exact s9),h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 t u cur snap
  clear part9
  have part10 (a : StateSnap)
      (guard10 : cbzIsZero 1 0 a.g = true) :
      RecordedContractN plan E P 1 (site img 10) (site img 14)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v10,r10,a10,s10,h10⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 10 14 ⟨1, 4, 0⟩ true rfl edge10 cur snap guard10
    exact ⟨v10,r10,a10,s10,h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after9 img t) guard10 v9 a9 s9
  have run10 := r9.append r10
  have log10 := h9.append h10
  clear part10 r9 r10 h9 h10 a9 s9
  exact ⟨v10,run10,a10,s10,log10⟩

end path2

namespace path3
def after9 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after10 (img : Image) (t : StateSnap) : StateSnap :=
  { (after9 img t) with fl := none }

def after11 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after10 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after10 img t).g)).1, (after10 img t).sp, (after10 img t).fl, (after10 img t).V⟩

def after12 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after11 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 21, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 21, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after11 img t).g)).1, (after11 img t).sp, (after11 img t).fl, (after11 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after12 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard10 : cbzIsZero 1 0 (after9 img t).g = false) :
    RecordedContractN plan E P 4 (site img 9) (site img 13)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part9 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step9 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 19⟩) (l.code 9 (by decide)) (l.code 10 (by decide)) (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v9,_,r9,a9,s9⟩ := step9 u cur snap
    have h9 := Recorded.noData (P := P) r9 det cur (op := listing.op 9)
      (l.code 9 (by decide)) (l.planAt 9 (by decide))
      (word_continues 9 (by decide)).ne (word_noRaise 9 (by decide)) rfl
    exact ⟨v9,r9,a9,(by dsimp only [atSnap]; exact s9),h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 t u cur snap
  clear part9
  have part10 (a : StateSnap)
      (guard10 : cbzIsZero 1 0 a.g = false) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v10,r10,a10,s10,h10⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 10 14 ⟨1, 4, 0⟩ false rfl edge10 cur snap guard10
    exact ⟨v10,r10,a10,s10,h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after9 img t) guard10 v9 a9 s9
  have run10 := r9.append r10
  have log10 := h9.append h10
  clear part10 r9 r10 h9 h10 a9 s9
  have part11 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step11 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 20, 0, 31, 2⟩) (l.code 11 (by decide)) (l.code 12 (by decide)) (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v11,_,r11,a11,s11⟩ := step11 u cur snap
    have h11 := Recorded.noData (P := P) r11 det cur (op := listing.op 11)
      (l.code 11 (by decide)) (l.planAt 11 (by decide))
      (word_continues 11 (by decide)).ne (word_noRaise 11 (by decide)) rfl
    exact ⟨v11,r11,a11,(by dsimp only [atSnap]; exact s11),h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 (after10 img t) v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear part11 run10 r11 log10 h11 a10 s10
  have part12 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 12) (site img 13)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 21, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 21, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step12 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 21, 0, 31, 1⟩) (l.code 12 (by decide)) (l.code 13 (by decide)) (word_continues 12 (by decide)) (word_noRaise 12 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v12,_,r12,a12,s12⟩ := step12 u cur snap
    have h12 := Recorded.noData (P := P) r12 det cur (op := listing.op 12)
      (l.code 12 (by decide)) (l.planAt 12 (by decide))
      (word_continues 12 (by decide)).ne (word_noRaise 12 (by decide)) rfl
    exact ⟨v12,r12,a12,(by dsimp only [atSnap]; exact s12),h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 (after11 img t) v11 a11 s11
  have run12 := run11.append r12
  have log12 := log11.append h12
  clear part12 run11 r12 log11 h12 a11 s11
  exact ⟨v12,run12,a12,s12,log12⟩

end path3

namespace path4
def after14 (_img : Image) (t : StateSnap) (d14 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 21 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d14)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after15 (img : Image) (t : StateSnap) (d14 : BitVec 64) : StateSnap :=
  ⟨(after14 img t d14).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after14 img t d14).g)).1, (after14 img t d14).sp, (after14 img t d14).fl, (after14 img t d14).V⟩

def after16 (img : Image) (t : StateSnap) (d14 : BitVec 64) (lo16 : BitVec 64) (hi16 : BitVec 64) : StateSnap :=
  ⟨(((after15 img t d14).g.setIfInBounds 19 lo16).setIfInBounds 20 hi16), (after15 img t d14).sp, (after15 img t d14).fl, (after15 img t d14).V⟩

def after17 (img : Image) (t : StateSnap) (d14 : BitVec 64) (lo16 : BitVec 64) (hi16 : BitVec 64) (lo17 : BitVec 64) (hi17 : BitVec 64) : StateSnap :=
  ⟨(((after16 img t d14 lo16 hi16).g.setIfInBounds 29 lo17).setIfInBounds 30 hi17), ((after16 img t d14 lo16 hi16).sp + BitVec.ofInt 64 (48)), (after16 img t d14 lo16 hi16).fl, (after16 img t d14 lo16 hi16).V⟩

def out (img : Image) (t : StateSnap) (d14 : BitVec 64) (lo16 : BitVec 64) (hi16 : BitVec 64) (lo17 : BitVec 64) (hi17 : BitVec 64) : StateSnap := (after17 img t d14 lo16 hi16 lo17 hi17)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d14 : BitVec 64) (lo16 : BitVec 64) (hi16 : BitVec 64) (lo17 : BitVec 64) (hi17 : BitVec 64)
    (span14 : SpanAt P ((baseOf (t).g (t).sp 31 + BitVec.ofInt 64 (32))) 8 8)
    (perm14 : ReadOK s t.V ((baseOf (t).g (t).sp 31 + BitVec.ofInt 64 (32))) 8 d14)
    (stack14 : stackOK t.sp 31)
    (span16 : SpanAt P ((after15 img t d14).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack16 : stackOK (after15 img t d14).sp 31)
    (perm16 : ReadOK s (after15 img t d14).V ((after15 img t d14).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo16 hi16))
    (span17 : SpanAt P (after16 img t d14 lo16 hi16).sp 16 8)
    (stack17 : stackOK (after16 img t d14 lo16 hi16).sp 31)
    (perm17 : ReadOK s (after16 img t d14 lo16 hi16).V (after16 img t d14 lo16 hi16).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo17 hi17)) :
    RecordedContractN plan E P 4 (site img 14) (site img 18)
      (atSnap s t) (atSnap s (out img t d14 lo16 hi16 lo17 hi17)) := by
  intro u cur snap
  have part14 (a : StateSnap)
      (span14 : SpanAt P ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32))) 8 8)
      (perm14 : ReadOK s a.V ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32))) 8 d14)
      (stack14 : stackOK a.sp 31) :
      RecordedContractN plan E P 1 (site img 14) (site img 15)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 21 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d14)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem14Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32)))) ⟨1,4,31,21⟩ (d14)
      ((l).code 14 (by decide)) ((l).code 15 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (stack14) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm14) (beq_iff_eq.mpr (span14).aligned)
    have mem14 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 21 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d14)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 31) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (32)) (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32))))
      ((l).planAt 14 (by decide)) (det) ((l).code 14 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide)) rfl
      (rfl) (stack14) (by decide) (span14) ⟨rfl,(d14),(perm14)⟩ mem14Timed
    obtain ⟨v14,r14,a14,s14,h14⟩ := mem14 u cur snap
    exact ⟨v14,r14,a14,s14,h14⟩
  obtain ⟨v14,r14,a14,s14,h14⟩ := part14 t span14 perm14 stack14 u cur snap
  clear part14
  have part15 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 15) (site img 16)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step15 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 19, 0, 31, 0⟩) (l.code 15 (by decide)) (l.code 16 (by decide)) (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v15,_,r15,a15,s15⟩ := step15 u cur snap
    have h15 := Recorded.noData (P := P) r15 det cur (op := listing.op 15)
      (l.code 15 (by decide)) (l.planAt 15 (by decide))
      (word_continues 15 (by decide)).ne (word_noRaise 15 (by decide)) rfl
    exact ⟨v15,r15,a15,(by dsimp only [atSnap]; exact s15),h15⟩
  obtain ⟨v15,r15,a15,s15,h15⟩ := part15 (after14 img t d14) v14 a14 s14
  have run15 := r14.append r15
  have log15 := h14.append h15
  clear part15 r14 r15 h14 h15 a14 s14
  have part16 (a : StateSnap)
      (span16 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack16 : stackOK a.sp 31)
      (perm16 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo16 hi16)) :
      RecordedContractN plan E P 1 (site img 16) (site img 17)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo16).setIfInBounds 20 hi16), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem16Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo16) (hi := hi16)
      ⟨1, 2, 20, 31, 19⟩ (l.code 16 (by decide)) (l.code 17 (by decide))
      (word_continues 16 (by decide)) (word_noRaise 16 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack16 perm16
    have mem16 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo16).setIfInBounds 20 hi16), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 16 (by decide)) det (l.code 16 (by decide))
      (word_continues 16 (by decide)) (word_noRaise 16 (by decide)) rfl
      rfl stack16 (by decide) span16 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo16 hi16),perm16⟩ mem16Timed
    obtain ⟨v16,r16,a16,s16,h16⟩ := mem16 u cur snap
    exact ⟨v16,r16,a16,s16,h16⟩
  obtain ⟨v16,r16,a16,s16,h16⟩ := part16 (after15 img t d14) span16 stack16 perm16 v15 a15 s15
  have run16 := run15.append r16
  have log16 := log15.append h16
  clear part16 run15 r16 log15 h16 a15 s15
  have part17 (a : StateSnap)
      (span17 : SpanAt P a.sp 16 8)
      (stack17 : stackOK a.sp 31)
      (perm17 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo17 hi17)) :
      RecordedContractN plan E P 1 (site img 17) (site img 18)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo17).setIfInBounds 30 hi17), (a.sp + BitVec.ofInt 64 (48)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem17Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo17) (hi := hi17)
      ⟨1, 6, 30, 31, 29⟩ (l.code 17 (by decide)) (l.code 18 (by decide))
      (word_continues 17 (by decide)) (word_noRaise 17 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack17 rfl) perm17
    have mem17 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo17).setIfInBounds 30 hi17), (a.sp + BitVec.ofInt 64 (48)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 17 (by decide)) det (l.code 17 (by decide))
      (word_continues 17 (by decide)) (word_noRaise 17 (by decide)) rfl
      (BitVec.add_zero a.sp) stack17 (by decide) span17 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo17 hi17),perm17⟩ mem17Timed
    obtain ⟨v17,r17,a17,s17,h17⟩ := mem17 u cur snap
    exact ⟨v17,r17,a17,s17,h17⟩
  obtain ⟨v17,r17,a17,s17,h17⟩ := part17 (after16 img t d14 lo16 hi16) span17 stack17 perm17 v16 a16 s16
  have run17 := run16.append r17
  have log17 := log16.append h17
  clear part17 run16 r17 log16 h17 a16 s16
  exact ⟨v17,run17,a17,s17,log17⟩

end path4

end CertiFFI.Card.Tests.CopyText.Steps.copy_text
end
