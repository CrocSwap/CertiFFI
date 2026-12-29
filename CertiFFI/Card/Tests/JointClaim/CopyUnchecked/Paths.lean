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
namespace CertiFFI.Card.Tests.CopyUnchecked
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
  | 0 => .stpPre ⟨1, 124, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .orr ⟨1, 0, 0, 0, 31, 20⟩
  | 4 => .bl 24
  | 5 => .addImm ⟨1, 19, 0, 1, 0⟩
  | 6 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 7 => .bl 41
  | 8 => .orr ⟨1, 0, 19, 0, 31, 2⟩
  | 9 => .orr ⟨1, 0, 20, 0, 31, 1⟩
  | 10 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 11 => .bl 29
  | 12 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 13 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 14 => .ldpPost ⟨1, 4, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 16
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f4, 0x94000018, 0x91000413, 0xaa1303e0, 0x94000029, 0xaa1303e2, 0xaa1403e1, 0xaa0003f3, 0x9400001d, 0xaa1303e0, 0xa94153f3, 0xa8c27bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 13 then 8 else if i = 14 then 8 else 1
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

end CertiFFI.Card.Tests.CopyUnchecked

namespace CertiFFI.Card.Tests.CopyUnchecked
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

end CertiFFI.Card.Tests.CopyUnchecked

namespace CertiFFI.Card.Tests.CopyUnchecked.Steps.copy_text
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 5, 6, 8, 9, 10, 12, 13, 14]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 124, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g, (after1 img t).sp, (after1 img t).fl, patch (after1 img t).V ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g))).extractLsb' (8 * j) 8)⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after2 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t).g)).1, (after2 img t).sp, (after2 img t).fl, (after2 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after3 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16)
    (span2 : SpanAt P ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack2 : stackOK (after1 img t).sp 31)
    (perm2 : WriteNormalOK E s ((after1 img t).sp + BitVec.ofInt 64 (16)) 16) :
    RecordedContractN plan E P 4 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (span0 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16 16)
      (stack0 : stackOK a.sp 31)
      (perm0 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 124, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem0Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩))
      ⟨1, 124, 30, 31, 29⟩ (l.code 0 (by decide)) (l.code 1 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack0 perm0.toWriteOK (beq_iff_eq.mpr span0.aligned)
    have mem0 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 124, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩))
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
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step3 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 20⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after2 img t) v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear part3 run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end path0

namespace path1
def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 19 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 19, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩

def after6 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after5 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t).g)).1, (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after6 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN plan E P 2 (site img 5) (site img 7)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 19 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 19, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 19, 0, 1, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step6 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 19, 0, 31, 0⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v6,_,r6,a6,s6⟩ := step6 u cur snap
    have h6 := Recorded.noData (P := P) r6 det cur (op := listing.op 6)
      (l.code 6 (by decide)) (l.planAt 6 (by decide))
      (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
    exact ⟨v6,r6,a6,(by dsimp only [atSnap]; exact s6),h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path1

namespace path2
def after8 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after9 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after8 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after8 img t).g)).1, (after8 img t).sp, (after8 img t).fl, (after8 img t).V⟩

def after10 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after9 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after9 img t).g)).1, (after9 img t).sp, (after9 img t).fl, (after9 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after10 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN plan E P 3 (site img 8) (site img 11)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part8 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step8 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 19, 0, 31, 2⟩) (l.code 8 (by decide)) (l.code 9 (by decide)) (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v8,_,r8,a8,s8⟩ := step8 u cur snap
    have h8 := Recorded.noData (P := P) r8 det cur (op := listing.op 8)
      (l.code 8 (by decide)) (l.planAt 8 (by decide))
      (word_continues 8 (by decide)).ne (word_noRaise 8 (by decide)) rfl
    exact ⟨v8,r8,a8,(by dsimp only [atSnap]; exact s8),h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 t u cur snap
  clear part8
  have part9 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step9 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 20, 0, 31, 1⟩) (l.code 9 (by decide)) (l.code 10 (by decide)) (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v9,_,r9,a9,s9⟩ := step9 u cur snap
    have h9 := Recorded.noData (P := P) r9 det cur (op := listing.op 9)
      (l.code 9 (by decide)) (l.planAt 9 (by decide))
      (word_continues 9 (by decide)).ne (word_noRaise 9 (by decide)) rfl
    exact ⟨v9,r9,a9,(by dsimp only [atSnap]; exact s9),h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t) v8 a8 s8
  have run9 := r8.append r9
  have log9 := h8.append h9
  clear part9 r8 r9 h8 h9 a8 s8
  have part10 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step10 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 19⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v10,_,r10,a10,s10⟩ := step10 u cur snap
    have h10 := Recorded.noData (P := P) r10 det cur (op := listing.op 10)
      (l.code 10 (by decide)) (l.planAt 10 (by decide))
      (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
    exact ⟨v10,r10,a10,(by dsimp only [atSnap]; exact s10),h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after9 img t) v9 a9 s9
  have run10 := run9.append r10
  have log10 := log9.append h10
  clear part10 run9 r10 log9 h10 a9 s9
  exact ⟨v10,run10,a10,s10,log10⟩

end path2

namespace path3
def after12 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after13 (img : Image) (t : StateSnap) (lo13 : BitVec 64) (hi13 : BitVec 64) : StateSnap :=
  ⟨(((after12 img t).g.setIfInBounds 19 lo13).setIfInBounds 20 hi13), (after12 img t).sp, (after12 img t).fl, (after12 img t).V⟩

def after14 (img : Image) (t : StateSnap) (lo13 : BitVec 64) (hi13 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) : StateSnap :=
  ⟨(((after13 img t lo13 hi13).g.setIfInBounds 29 lo14).setIfInBounds 30 hi14), ((after13 img t lo13 hi13).sp + BitVec.ofInt 64 (32)), (after13 img t lo13 hi13).fl, (after13 img t lo13 hi13).V⟩

def out (img : Image) (t : StateSnap) (lo13 : BitVec 64) (hi13 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) : StateSnap := (after14 img t lo13 hi13 lo14 hi14)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo13 : BitVec 64) (hi13 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64)
    (span13 : SpanAt P ((after12 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack13 : stackOK (after12 img t).sp 31)
    (perm13 : ReadOK s (after12 img t).V ((after12 img t).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo13 hi13))
    (span14 : SpanAt P (after13 img t lo13 hi13).sp 16 8)
    (stack14 : stackOK (after13 img t lo13 hi13).sp 31)
    (perm14 : ReadOK s (after13 img t lo13 hi13).V (after13 img t lo13 hi13).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14)) :
    RecordedContractN plan E P 3 (site img 12) (site img 15)
      (atSnap s t) (atSnap s (out img t lo13 hi13 lo14 hi14)) := by
  intro u cur snap
  have part12 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 12) (site img 13)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step12 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 19, 0, 31, 0⟩) (l.code 12 (by decide)) (l.code 13 (by decide)) (word_continues 12 (by decide)) (word_noRaise 12 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v12,_,r12,a12,s12⟩ := step12 u cur snap
    have h12 := Recorded.noData (P := P) r12 det cur (op := listing.op 12)
      (l.code 12 (by decide)) (l.planAt 12 (by decide))
      (word_continues 12 (by decide)).ne (word_noRaise 12 (by decide)) rfl
    exact ⟨v12,r12,a12,(by dsimp only [atSnap]; exact s12),h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 t u cur snap
  clear part12
  have part13 (a : StateSnap)
      (span13 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack13 : stackOK a.sp 31)
      (perm13 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo13 hi13)) :
      RecordedContractN plan E P 1 (site img 13) (site img 14)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo13).setIfInBounds 20 hi13), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem13Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo13) (hi := hi13)
      ⟨1, 2, 20, 31, 19⟩ (l.code 13 (by decide)) (l.code 14 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack13 perm13
    have mem13 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo13).setIfInBounds 20 hi13), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 13 (by decide)) det (l.code 13 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) rfl
      rfl stack13 (by decide) span13 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo13 hi13),perm13⟩ mem13Timed
    obtain ⟨v13,r13,a13,s13,h13⟩ := mem13 u cur snap
    exact ⟨v13,r13,a13,s13,h13⟩
  obtain ⟨v13,r13,a13,s13,h13⟩ := part13 (after12 img t) span13 stack13 perm13 v12 a12 s12
  have run13 := r12.append r13
  have log13 := h12.append h13
  clear part13 r12 r13 h12 h13 a12 s12
  have part14 (a : StateSnap)
      (span14 : SpanAt P a.sp 16 8)
      (stack14 : stackOK a.sp 31)
      (perm14 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14)) :
      RecordedContractN plan E P 1 (site img 14) (site img 15)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo14).setIfInBounds 30 hi14), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem14Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo14) (hi := hi14)
      ⟨1, 4, 30, 31, 29⟩ (l.code 14 (by decide)) (l.code 15 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack14 rfl) perm14
    have mem14 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo14).setIfInBounds 30 hi14), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 14 (by decide)) det (l.code 14 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide)) rfl
      (BitVec.add_zero a.sp) stack14 (by decide) span14 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14),perm14⟩ mem14Timed
    obtain ⟨v14,r14,a14,s14,h14⟩ := mem14 u cur snap
    exact ⟨v14,r14,a14,s14,h14⟩
  obtain ⟨v14,r14,a14,s14,h14⟩ := part14 (after13 img t lo13 hi13) span14 stack14 perm14 v13 a13 s13
  have run14 := run13.append r14
  have log14 := log13.append h14
  clear part14 run13 r14 log13 h14 a13 s13
  exact ⟨v14,run14,a14,s14,log14⟩

end path3

end CertiFFI.Card.Tests.CopyUnchecked.Steps.copy_text
end
