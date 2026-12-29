/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Certify
public import CertiFFI.Card.Entry.CallSafety.Anywhere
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
namespace CertiFFI.Card.Tests.DropPairStub
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  drop_pairPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x5f0⟩

namespace Steps.drop_pair

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 124, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .strU ⟨1, 2, 31, 19⟩
  | 3 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 4 => .ldrU ⟨1, 0, 0, 0⟩
  | 5 => .bl 67108795
  | 6 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 7 => .bl 67108793
  | 8 => .ldrU ⟨1, 2, 31, 19⟩
  | 9 => .ldpPost ⟨1, 4, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 11
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xf9000bf3, 0xaa0003f3, 0xf9400000, 0x97ffffbb, 0xaa1303e0, 0x97ffffb9, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 4 then 8 else if i = 8 then 8 else if i = 9 then 8 else 1
abbrev site (img : Image) := Layout.pc img.drop_pairPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.drop_pairPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).drop_pairPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x5f0) (by decide +kernel) page low h (by decide +kernel)

end Steps.drop_pair

end CertiFFI.Card.Tests.DropPairStub

namespace CertiFFI.Card.Tests.DropPairStub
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

end CertiFFI.Card.Tests.DropPairStub

namespace CertiFFI.Card.Tests.DropPairStub.Steps.drop_pair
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 4, 6, 8, 9]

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
  (⟨((after1 img t)).g, ((after1 img t)).sp, ((after1 img t)).fl, patch ((after1 img t)).V (((baseOf ((after1 img t)).g ((after1 img t)).sp 31 + BitVec.ofInt 64 (16)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr ((after1 img t)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after2 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t).g)).1, (after2 img t).sp, (after2 img t).fl, (after2 img t).V⟩

def after4 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (⟨(((after3 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), ((after3 img t)).sp, ((after3 img t)).fl, ((after3 img t)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap := (after4 img t d4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 64)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16)
    (span2 : SpanAt P ((baseOf ((after1 img t)).g ((after1 img t)).sp 31 + BitVec.ofInt 64 (16))) 8 8)
    (perm2 : WriteNormalOK E s ((baseOf ((after1 img t)).g ((after1 img t)).sp 31 + BitVec.ofInt 64 (16))) 8)
    (stack2 : stackOK (after1 img t).sp 31)
    (span4 : SpanAt P ((baseOf ((after3 img t)).g ((after3 img t)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm4 : ReadOK s (after3 img t).V ((baseOf ((after3 img t)).g ((after3 img t)).sp 0 + BitVec.ofInt 64 (0))) 8 d4) :
    RecordedContractN plan E P 5 (site img 0) (site img 5)
      (atSnap s t) (atSnap s (out img t d4)) := by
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
      (span2 : SpanAt P ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16))) 8 8)
      (perm2 : WriteNormalOK E s ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16))) 8)
      (stack2 : stackOK a.sp 31) :
      RecordedContractN plan E P 1 (site img 2) (site img 3)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem2Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16)))) ⟨1,2,31,19⟩
      ((l).code 2 (by decide)) ((l).code 3 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (stack2) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm2).toWriteOK (beq_iff_eq.mpr (span2).aligned)
    have mem2 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 31) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (16)) (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16))))
      ((l).planAt 2 (by decide)) (det) ((l).code 2 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
      (rfl) (stack2) (by decide) (span2) (perm2) mem2Timed
    obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 u cur snap
    exact ⟨v2,r2,a2,s2,h2⟩
  obtain ⟨v2,r2,a2,s2,h2⟩ := part2 (after1 img t) span2 perm2 stack2 v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear part2 run1 r2 log1 h2 a1 s1
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step3 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 19⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after2 img t) v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear part3 run2 r3 log2 h3 a2 s2
  have part4 (a : StateSnap)
      (span4 : SpanAt P ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 8)
      (perm4 : ReadOK s a.V ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 d4) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem4Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,0⟩ (d4)
      ((l).code 4 (by decide)) ((l).code 5 (by decide))
      (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm4) (beq_iff_eq.mpr (span4).aligned)
    have mem4 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 0) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))))
      ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
      (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
    obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
    exact ⟨v4,r4,a4,s4,h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after3 img t) span4 perm4 v3 a3 s3
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear part4 run3 r4 log3 h4 a3 s3
  exact ⟨v4,run4,a4,s4,log4⟩

end path0

namespace path1
def after6 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after6 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN plan E P 1 (site img 6) (site img 7)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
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
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 t u cur snap
  clear part6
  exact ⟨v6,r6,a6,s6,h6⟩

end path1

namespace path2
def after8 (_img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 19 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d8 : BitVec 64) (lo9 : BitVec 64) (hi9 : BitVec 64) : StateSnap :=
  ⟨(((after8 img t d8).g.setIfInBounds 29 lo9).setIfInBounds 30 hi9), ((after8 img t d8).sp + BitVec.ofInt 64 (32)), (after8 img t d8).fl, (after8 img t d8).V⟩

def out (img : Image) (t : StateSnap) (d8 : BitVec 64) (lo9 : BitVec 64) (hi9 : BitVec 64) : StateSnap := (after9 img t d8 lo9 hi9)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 64) (lo9 : BitVec 64) (hi9 : BitVec 64)
    (span8 : SpanAt P ((baseOf (t).g (t).sp 31 + BitVec.ofInt 64 (16))) 8 8)
    (perm8 : ReadOK s t.V ((baseOf (t).g (t).sp 31 + BitVec.ofInt 64 (16))) 8 d8)
    (stack8 : stackOK t.sp 31)
    (span9 : SpanAt P (after8 img t d8).sp 16 8)
    (stack9 : stackOK (after8 img t d8).sp 31)
    (perm9 : ReadOK s (after8 img t d8).V (after8 img t d8).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo9 hi9)) :
    RecordedContractN plan E P 2 (site img 8) (site img 10)
      (atSnap s t) (atSnap s (out img t d8 lo9 hi9)) := by
  intro u cur snap
  have part8 (a : StateSnap)
      (span8 : SpanAt P ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16))) 8 8)
      (perm8 : ReadOK s a.V ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16))) 8 d8)
      (stack8 : stackOK a.sp 31) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 19 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem8Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16)))) ⟨1,2,31,19⟩ (d8)
      ((l).code 8 (by decide)) ((l).code 9 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (stack8) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm8) (beq_iff_eq.mpr (span8).aligned)
    have mem8 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 19 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 31) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (16)) (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (16))))
      ((l).planAt 8 (by decide)) (det) ((l).code 8 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) rfl
      (rfl) (stack8) (by decide) (span8) ⟨rfl,(d8),(perm8)⟩ mem8Timed
    obtain ⟨v8,r8,a8,s8,h8⟩ := mem8 u cur snap
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 t span8 perm8 stack8 u cur snap
  clear part8
  have part9 (a : StateSnap)
      (span9 : SpanAt P a.sp 16 8)
      (stack9 : stackOK a.sp 31)
      (perm9 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo9 hi9)) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo9).setIfInBounds 30 hi9), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem9Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo9) (hi := hi9)
      ⟨1, 4, 30, 31, 29⟩ (l.code 9 (by decide)) (l.code 10 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack9 rfl) perm9
    have mem9 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo9).setIfInBounds 30 hi9), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 9 (by decide)) det (l.code 9 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) rfl
      (BitVec.add_zero a.sp) stack9 (by decide) span9 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo9 hi9),perm9⟩ mem9Timed
    obtain ⟨v9,r9,a9,s9,h9⟩ := mem9 u cur snap
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t d8) span9 stack9 perm9 v8 a8 s8
  have run9 := r8.append r9
  have log9 := h8.append h9
  clear part9 r8 r9 h8 h9 a8 s8
  exact ⟨v9,run9,a9,s9,log9⟩

end path2

end CertiFFI.Card.Tests.DropPairStub.Steps.drop_pair
end
