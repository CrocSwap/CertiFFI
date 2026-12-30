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
namespace CertiFFI.Card.Tests.JointClaim.TwoBlocks
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  twoPC : BitVec 64

def image : Image := ⟨0x10000000⟩

namespace Steps.two

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 124, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .orr ⟨1, 0, 0, 0, 31, 20⟩
  | 4 => .bl 12
  | 5 => .cbz ⟨1, 10, 0⟩
  | 6 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 7 => .orr ⟨1, 0, 20, 0, 31, 0⟩
  | 8 => .bl 8
  | 9 => .cbz ⟨1, 6, 0⟩
  | 10 => .bl 18
  | 11 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 12 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 13 => .ldpPost ⟨1, 4, 30, 31, 29⟩
  | 14 => .ret ⟨30⟩
  | _ => .bl 9

def listing : Listing.Text where
  entry := 0
  count := 16
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f4, 0x9400000c, 0xb4000140, 0xaa0003f3, 0xaa1403e0, 0x94000008, 0xb40000c0, 0x94000012, 0xaa1303e0, 0xa94153f3, 0xa8c27bfd, 0xd65f03c0, 0x94000009] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 12 then 8 else if i = 13 then 8 else 1
abbrev site (img : Image) := Layout.pc img.twoPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.twoPC listing width

def accessPlan := Layout.plan (fun _ => image.twoPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.twoPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.two

end CertiFFI.Card.Tests.JointClaim.TwoBlocks

namespace CertiFFI.Card.Tests.JointClaim.TwoBlocks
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

end CertiFFI.Card.Tests.JointClaim.TwoBlocks

namespace CertiFFI.Card.Tests.JointClaim.TwoBlocks.Steps.two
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 6, 7, 11, 12, 13]

abbrev words_ok.words : List (BitVec 32) := [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f4, 0xaa0003f3, 0xaa1403e0, 0xaa1303e0, 0xa94153f3, 0xa8c27bfd]

theorem words_ok.all : (words_ok.words.all (fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i) = true) ∧
    ([(5, 15, 10#19), (9, 15, 6#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true) := by
  decide +kernel

theorem words_ok.map (l : List Nat) :
    l.all (fun i => wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) =
    (l.map listing.words).all (fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i) := by
  simp
  rfl

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  have h : checkedWords.map listing.words = words_ok.words := by decide +kernel
  rw [words_ok.map, h]
  exact words_ok.all.1

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(5, 15, 10#19), (9, 15, 6#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true :=
  words_ok.all.2

theorem edge5 : Loop.edgeOK listing 5 15 10#19 = true :=
  List.all_eq_true.mp edges_ok (5, 15, 10#19) (by decide)

theorem edge9 : Loop.edgeOK listing 9 15 6#19 = true :=
  List.all_eq_true.mp edges_ok (9, 15, 6#19) (by decide)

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
def after5 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after5 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard5 : cbzIsZero 1 0 t.g = true) :
    RecordedContractN plan E P 1 (site img 5) (site img 15)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part5 (a : StateSnap)
      (guard5 : cbzIsZero 1 0 a.g = true) :
      RecordedContractN plan E P 1 (site img 5) (site img 15)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v5,r5,a5,s5,h5⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 5 15 ⟨1, 10, 0⟩ true rfl edge5 cur snap guard5
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t guard5 u cur snap
  clear part5
  exact ⟨v5,r5,a5,s5,h5⟩

end path1

namespace path2
def after5 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after6 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after5 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t).g)).1, (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after6 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t).g)).1, (after6 img t).sp, (after6 img t).fl, (after6 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after7 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard5 : cbzIsZero 1 0 t.g = false) :
    RecordedContractN plan E P 3 (site img 5) (site img 8)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part5 (a : StateSnap)
      (guard5 : cbzIsZero 1 0 a.g = false) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v5,r5,a5,s5,h5⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 5 15 ⟨1, 10, 0⟩ false rfl edge5 cur snap guard5
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t guard5 u cur snap
  clear part5
  have part6 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step6 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 19⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v6,_,r6,a6,s6⟩ := step6 u cur snap
    have h6 := Recorded.noData (P := P) r6 det cur (op := listing.op 6)
      (l.code 6 (by decide)) (l.planAt 6 (by decide))
      (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
    exact ⟨v6,r6,a6,(by dsimp only [atSnap]; exact s6),h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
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
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path2

namespace path3
def after9 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after9 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard9 : cbzIsZero 1 0 t.g = true) :
    RecordedContractN plan E P 1 (site img 9) (site img 15)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part9 (a : StateSnap)
      (guard9 : cbzIsZero 1 0 a.g = true) :
      RecordedContractN plan E P 1 (site img 9) (site img 15)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v9,r9,a9,s9,h9⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 9 15 ⟨1, 6, 0⟩ true rfl edge9 cur snap guard9
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 t guard9 u cur snap
  clear part9
  exact ⟨v9,r9,a9,s9,h9⟩

end path3

namespace path4
def after9 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after9 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard9 : cbzIsZero 1 0 t.g = false) :
    RecordedContractN plan E P 1 (site img 9) (site img 10)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part9 (a : StateSnap)
      (guard9 : cbzIsZero 1 0 a.g = false) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v9,r9,a9,s9,h9⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 9 15 ⟨1, 6, 0⟩ false rfl edge9 cur snap guard9
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 t guard9 u cur snap
  clear part9
  exact ⟨v9,r9,a9,s9,h9⟩

end path4

namespace path5
def after11 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after12 (img : Image) (t : StateSnap) (lo12 : BitVec 64) (hi12 : BitVec 64) : StateSnap :=
  ⟨(((after11 img t).g.setIfInBounds 19 lo12).setIfInBounds 20 hi12), (after11 img t).sp, (after11 img t).fl, (after11 img t).V⟩

def after13 (img : Image) (t : StateSnap) (lo12 : BitVec 64) (hi12 : BitVec 64) (lo13 : BitVec 64) (hi13 : BitVec 64) : StateSnap :=
  ⟨(((after12 img t lo12 hi12).g.setIfInBounds 29 lo13).setIfInBounds 30 hi13), ((after12 img t lo12 hi12).sp + BitVec.ofInt 64 (32)), (after12 img t lo12 hi12).fl, (after12 img t lo12 hi12).V⟩

def out (img : Image) (t : StateSnap) (lo12 : BitVec 64) (hi12 : BitVec 64) (lo13 : BitVec 64) (hi13 : BitVec 64) : StateSnap := (after13 img t lo12 hi12 lo13 hi13)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo12 : BitVec 64) (hi12 : BitVec 64) (lo13 : BitVec 64) (hi13 : BitVec 64)
    (span12 : SpanAt P ((after11 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack12 : stackOK (after11 img t).sp 31)
    (perm12 : ReadOK s (after11 img t).V ((after11 img t).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo12 hi12))
    (span13 : SpanAt P (after12 img t lo12 hi12).sp 16 8)
    (stack13 : stackOK (after12 img t lo12 hi12).sp 31)
    (perm13 : ReadOK s (after12 img t lo12 hi12).V (after12 img t lo12 hi12).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo13 hi13)) :
    RecordedContractN plan E P 3 (site img 11) (site img 14)
      (atSnap s t) (atSnap s (out img t lo12 hi12 lo13 hi13)) := by
  intro u cur snap
  have part11 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step11 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 19, 0, 31, 0⟩) (l.code 11 (by decide)) (l.code 12 (by decide)) (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v11,_,r11,a11,s11⟩ := step11 u cur snap
    have h11 := Recorded.noData (P := P) r11 det cur (op := listing.op 11)
      (l.code 11 (by decide)) (l.planAt 11 (by decide))
      (word_continues 11 (by decide)).ne (word_noRaise 11 (by decide)) rfl
    exact ⟨v11,r11,a11,(by dsimp only [atSnap]; exact s11),h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 t u cur snap
  clear part11
  have part12 (a : StateSnap)
      (span12 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack12 : stackOK a.sp 31)
      (perm12 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo12 hi12)) :
      RecordedContractN plan E P 1 (site img 12) (site img 13)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo12).setIfInBounds 20 hi12), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem12Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo12) (hi := hi12)
      ⟨1, 2, 20, 31, 19⟩ (l.code 12 (by decide)) (l.code 13 (by decide))
      (word_continues 12 (by decide)) (word_noRaise 12 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack12 perm12
    have mem12 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo12).setIfInBounds 20 hi12), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 12 (by decide)) det (l.code 12 (by decide))
      (word_continues 12 (by decide)) (word_noRaise 12 (by decide)) rfl
      rfl stack12 (by decide) span12 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo12 hi12),perm12⟩ mem12Timed
    obtain ⟨v12,r12,a12,s12,h12⟩ := mem12 u cur snap
    exact ⟨v12,r12,a12,s12,h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 (after11 img t) span12 stack12 perm12 v11 a11 s11
  have run12 := r11.append r12
  have log12 := h11.append h12
  clear part12 r11 r12 h11 h12 a11 s11
  have part13 (a : StateSnap)
      (span13 : SpanAt P a.sp 16 8)
      (stack13 : stackOK a.sp 31)
      (perm13 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo13 hi13)) :
      RecordedContractN plan E P 1 (site img 13) (site img 14)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo13).setIfInBounds 30 hi13), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem13Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo13) (hi := hi13)
      ⟨1, 4, 30, 31, 29⟩ (l.code 13 (by decide)) (l.code 14 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack13 rfl) perm13
    have mem13 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo13).setIfInBounds 30 hi13), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 13 (by decide)) det (l.code 13 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) rfl
      (BitVec.add_zero a.sp) stack13 (by decide) span13 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo13 hi13),perm13⟩ mem13Timed
    obtain ⟨v13,r13,a13,s13,h13⟩ := mem13 u cur snap
    exact ⟨v13,r13,a13,s13,h13⟩
  obtain ⟨v13,r13,a13,s13,h13⟩ := part13 (after12 img t lo12 hi12) span13 stack13 perm13 v12 a12 s12
  have run13 := run12.append r13
  have log13 := log12.append h13
  clear part13 run12 r13 log12 h13 a12 s12
  exact ⟨v13,run13,a13,s13,log13⟩

end path5

end CertiFFI.Card.Tests.JointClaim.TwoBlocks.Steps.two
end
