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
namespace CertiFFI.Card.Tests.SetText.Wrong2
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  set_textPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x310⟩

namespace Steps.set_text

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 122, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .orr ⟨1, 0, 1, 0, 31, 19⟩
  | 4 => .orr ⟨1, 0, 2, 0, 31, 1⟩
  | 5 => .stp ⟨1, 4, 22, 31, 21⟩
  | 6 => .orr ⟨1, 0, 2, 0, 31, 22⟩
  | 7 => .orr ⟨1, 0, 0, 0, 31, 21⟩
  | 8 => .ldrU ⟨1, 0, 19, 2⟩
  | 9 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 10 => .blr ⟨2⟩
  | 11 => .cbz ⟨1, 13, 0⟩
  | 12 => .strbU ⟨0, 0, 31⟩
  | 13 => .orr ⟨1, 0, 0, 0, 31, 20⟩
  | 14 => .orr ⟨1, 0, 19, 0, 31, 1⟩
  | 15 => .ldrU ⟨1, 0, 21, 0⟩
  | 16 => .ldrU ⟨1, 1, 19, 2⟩
  | 17 => .blr ⟨2⟩
  | 18 => .stp ⟨1, 0, 22, 21, 20⟩
  | 19 => .movz ⟨0, 0, 1, 0⟩
  | 20 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 21 => .ldp ⟨1, 4, 22, 31, 21⟩
  | 22 => .ldpPost ⟨1, 6, 30, 31, 29⟩
  | 23 => .ret ⟨30⟩
  | 24 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 25 => .movz ⟨0, 0, 0, 0⟩
  | 26 => .ldp ⟨1, 4, 22, 31, 21⟩
  | 27 => .ldpPost ⟨1, 6, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 29
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xaa0103f3, 0xaa0203e1, 0xa9025bf5, 0xaa0203f6, 0xaa0003f5, 0xf9400262, 0xaa1303e0, 0xd63f0040, 0xb40001a0, 0x3900001f, 0xaa0003f4, 0xaa1303e1, 0xf94002a0, 0xf9400662, 0xd63f0040, 0xa9005ab4, 0x52800020, 0xa94153f3, 0xa9425bf5, 0xa8c37bfd, 0xd65f03c0, 0xa94153f3, 0x52800000, 0xa9425bf5, 0xa8c37bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 5 then 8 else if i = 8 then 8 else if i = 15 then 8 else if i = 16 then 8 else if i = 18 then 8 else if i = 20 then 8 else if i = 21 then 8 else if i = 22 then 8 else if i = 24 then 8 else if i = 26 then 8 else if i = 27 then 8 else 1
abbrev site (img : Image) := Layout.pc img.set_textPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.set_textPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).set_textPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x310) (by decide +kernel) page low h (by decide +kernel)

end Steps.set_text

end CertiFFI.Card.Tests.SetText.Wrong2

namespace CertiFFI.Card.Tests.SetText.Wrong2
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

end CertiFFI.Card.Tests.SetText.Wrong2

namespace CertiFFI.Card.Tests.SetText.Wrong2.Steps.set_text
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(11, 24, 13#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge11 : Loop.edgeOK listing 11 24 13#19 = true :=
  List.all_eq_true.mp edges_ok (11, 24, 13#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 122, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g, (after1 img t).sp, (after1 img t).fl, patch (after1 img t).V ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g))).extractLsb' (8 * j) 8)⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after2 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t).g)).1, (after2 img t).sp, (after2 img t).fl, (after2 img t).V⟩

def after4 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after3 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after3 img t).g)).1, (after3 img t).sp, (after3 img t).fl, (after3 img t).V⟩

def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after4 img t).g, (after4 img t).sp, (after4 img t).fl, patch (after4 img t).V ((after4 img t).sp + BitVec.ofInt 64 (32)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (IsaWitness.Release.Export.KitL1.onGpr (after4 img t).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (IsaWitness.Release.Export.KitL1.onGpr (after4 img t).g))).extractLsb' (8 * j) 8)⟩

def after6 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after5 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 22⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 22⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t).g)).1, (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after6 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 21⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 21⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t).g)).1, (after6 img t).sp, (after6 img t).fl, (after6 img t).V⟩

def after8 (img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap :=
  (⟨(((after7 img t)).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))), ((after7 img t)).sp, ((after7 img t)).fl, ((after7 img t)).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap :=
  ⟨(after8 img t d8).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after8 img t d8).g)).1, (after8 img t d8).sp, (after8 img t d8).fl, (after8 img t d8).V⟩

def out (img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap := (after9 img t d8)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 64)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩) 16)
    (span2 : SpanAt P ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack2 : stackOK (after1 img t).sp 31)
    (perm2 : WriteNormalOK E s ((after1 img t).sp + BitVec.ofInt 64 (16)) 16)
    (span5 : SpanAt P ((after4 img t).sp + BitVec.ofInt 64 (32)) 16 8)
    (stack5 : stackOK (after4 img t).sp 31)
    (perm5 : WriteNormalOK E s ((after4 img t).sp + BitVec.ofInt 64 (32)) 16)
    (span8 : SpanAt P ((baseOf ((after7 img t)).g ((after7 img t)).sp 19 + BitVec.ofInt 64 (0))) 8 8)
    (perm8 : ReadOK s (after7 img t).V ((baseOf ((after7 img t)).g ((after7 img t)).sp 19 + BitVec.ofInt 64 (0))) 8 d8) :
    RecordedContractN plan E P 10 (site img 0) (site img 10)
      (atSnap s t) (atSnap s (out img t d8)) := by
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
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step3 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 0, 31, 19⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after2 img t) v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear part3 run2 r3 log2 h3 a2 s2
  have part4 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step4 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 2, 0, 31, 1⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v4,_,r4,a4,s4⟩ := step4 u cur snap
    have h4 := Recorded.noData (P := P) r4 det cur (op := listing.op 4)
      (l.code 4 (by decide)) (l.planAt 4 (by decide))
      (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
    exact ⟨v4,r4,a4,(by dsimp only [atSnap]; exact s4),h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after3 img t) v3 a3 s3
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear part4 run3 r4 log3 h4 a3 s3
  have part5 (a : StateSnap)
      (span5 : SpanAt P (a.sp + BitVec.ofInt 64 (32)) 16 8)
      (stack5 : stackOK a.sp 31)
      (perm5 : WriteNormalOK E s (a.sp + BitVec.ofInt 64 (32)) 16) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofInt 64 (32)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) := by
    intro u cur snap
    have mem5Timed := stepStpXHalfTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (32)))
      ⟨1, 4, 22, 31, 21⟩ (l.code 5 (by decide)) (l.code 6 (by decide))
      (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl stack5 perm5 (beq_iff_eq.mpr span5.aligned)
    have mem5 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofInt 64 (32)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := BitVec.ofInt 64 (32)) (b := (a.sp + BitVec.ofInt 64 (32)))
      (l.planAt 5 (by decide)) det (l.code 5 (by decide))
      (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
      rfl stack5 (by decide) span5 perm5 mem5Timed
    obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 u cur snap
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t) span5 stack5 perm5 v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear part5 run4 r5 log4 h5 a4 s4
  have part6 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 22⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 22⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step6 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 2, 0, 31, 22⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v6,_,r6,a6,s6⟩ := step6 u cur snap
    have h6 := Recorded.noData (P := P) r6 det cur (op := listing.op 6)
      (l.code 6 (by decide)) (l.planAt 6 (by decide))
      (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
    exact ⟨v6,r6,a6,(by dsimp only [atSnap]; exact s6),h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) v5 a5 s5
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear part6 run5 r6 log5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 21⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 21⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step7 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 21⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap)
      (span8 : SpanAt P ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (0))) 8 8)
      (perm8 : ReadOK s a.V ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (0))) 8 d8) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem8Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (0)))) ⟨1,0,19,2⟩ (d8)
      ((l).code 8 (by decide)) ((l).code 9 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm8) (beq_iff_eq.mpr (span8).aligned)
    have mem8 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 19) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (0))))
      ((l).planAt 8 (by decide)) (det) ((l).code 8 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span8) ⟨rfl,(d8),(perm8)⟩ mem8Timed
    obtain ⟨v8,r8,a8,s8,h8⟩ := mem8 u cur snap
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t) span8 perm8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  have part9 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step9 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 19, 0, 31, 0⟩) (l.code 9 (by decide)) (l.code 10 (by decide)) (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v9,_,r9,a9,s9⟩ := step9 u cur snap
    have h9 := Recorded.noData (P := P) r9 det cur (op := listing.op 9)
      (l.code 9 (by decide)) (l.planAt 9 (by decide))
      (word_continues 9 (by decide)).ne (word_noRaise 9 (by decide)) rfl
    exact ⟨v9,r9,a9,(by dsimp only [atSnap]; exact s9),h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t d8) v8 a8 s8
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear part9 run8 r9 log8 h9 a8 s8
  exact ⟨v9,run9,a9,s9,log9⟩

end path0

namespace path1
def after11 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after24 (img : Image) (t : StateSnap) (lo24 : BitVec 64) (hi24 : BitVec 64) : StateSnap :=
  ⟨(((after11 img t).g.setIfInBounds 19 lo24).setIfInBounds 20 hi24), (after11 img t).sp, (after11 img t).fl, (after11 img t).V⟩

def after25 (img : Image) (t : StateSnap) (lo24 : BitVec 64) (hi24 : BitVec 64) : StateSnap :=
  ⟨(after24 img t lo24 hi24).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) (after24 img t lo24 hi24).g), (after24 img t lo24 hi24).sp, (after24 img t lo24 hi24).fl, (after24 img t lo24 hi24).V⟩

def after26 (img : Image) (t : StateSnap) (lo24 : BitVec 64) (hi24 : BitVec 64) (lo26 : BitVec 64) (hi26 : BitVec 64) : StateSnap :=
  ⟨(((after25 img t lo24 hi24).g.setIfInBounds 21 lo26).setIfInBounds 22 hi26), (after25 img t lo24 hi24).sp, (after25 img t lo24 hi24).fl, (after25 img t lo24 hi24).V⟩

def after27 (img : Image) (t : StateSnap) (lo24 : BitVec 64) (hi24 : BitVec 64) (lo26 : BitVec 64) (hi26 : BitVec 64) (lo27 : BitVec 64) (hi27 : BitVec 64) : StateSnap :=
  ⟨(((after26 img t lo24 hi24 lo26 hi26).g.setIfInBounds 29 lo27).setIfInBounds 30 hi27), ((after26 img t lo24 hi24 lo26 hi26).sp + BitVec.ofInt 64 (48)), (after26 img t lo24 hi24 lo26 hi26).fl, (after26 img t lo24 hi24 lo26 hi26).V⟩

def out (img : Image) (t : StateSnap) (lo24 : BitVec 64) (hi24 : BitVec 64) (lo26 : BitVec 64) (hi26 : BitVec 64) (lo27 : BitVec 64) (hi27 : BitVec 64) : StateSnap := (after27 img t lo24 hi24 lo26 hi26 lo27 hi27)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo24 : BitVec 64) (hi24 : BitVec 64) (lo26 : BitVec 64) (hi26 : BitVec 64) (lo27 : BitVec 64) (hi27 : BitVec 64)
    (guard11 : cbzIsZero 1 0 t.g = true)
    (span24 : SpanAt P ((after11 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack24 : stackOK (after11 img t).sp 31)
    (perm24 : ReadOK s (after11 img t).V ((after11 img t).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo24 hi24))
    (span26 : SpanAt P ((after25 img t lo24 hi24).sp + BitVec.ofInt 64 (32)) 16 8)
    (stack26 : stackOK (after25 img t lo24 hi24).sp 31)
    (perm26 : ReadOK s (after25 img t lo24 hi24).V ((after25 img t lo24 hi24).sp + BitVec.ofInt 64 (32)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo26 hi26))
    (span27 : SpanAt P (after26 img t lo24 hi24 lo26 hi26).sp 16 8)
    (stack27 : stackOK (after26 img t lo24 hi24 lo26 hi26).sp 31)
    (perm27 : ReadOK s (after26 img t lo24 hi24 lo26 hi26).V (after26 img t lo24 hi24 lo26 hi26).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo27 hi27)) :
    RecordedContractN plan E P 5 (site img 11) (site img 28)
      (atSnap s t) (atSnap s (out img t lo24 hi24 lo26 hi26 lo27 hi27)) := by
  intro u cur snap
  have part11 (a : StateSnap)
      (guard11 : cbzIsZero 1 0 a.g = true) :
      RecordedContractN plan E P 1 (site img 11) (site img 24)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v11,r11,a11,s11,h11⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 11 24 ⟨1, 13, 0⟩ true rfl edge11 cur snap guard11
    exact ⟨v11,r11,a11,s11,h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 t guard11 u cur snap
  clear part11
  have part24 (a : StateSnap)
      (span24 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack24 : stackOK a.sp 31)
      (perm24 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo24 hi24)) :
      RecordedContractN plan E P 1 (site img 24) (site img 25)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo24).setIfInBounds 20 hi24), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem24Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo24) (hi := hi24)
      ⟨1, 2, 20, 31, 19⟩ (l.code 24 (by decide)) (l.code 25 (by decide))
      (word_continues 24 (by decide)) (word_noRaise 24 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack24 perm24
    have mem24 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo24).setIfInBounds 20 hi24), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 24 (by decide)) det (l.code 24 (by decide))
      (word_continues 24 (by decide)) (word_noRaise 24 (by decide)) rfl
      rfl stack24 (by decide) span24 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo24 hi24),perm24⟩ mem24Timed
    obtain ⟨v24,r24,a24,s24,h24⟩ := mem24 u cur snap
    exact ⟨v24,r24,a24,s24,h24⟩
  obtain ⟨v24,r24,a24,s24,h24⟩ := part24 (after11 img t) span24 stack24 perm24 v11 a11 s11
  have run24 := r11.append r24
  have log24 := h11.append h24
  clear part24 r11 r24 h11 h24 a11 s11
  have part25 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 25) (site img 26)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step25 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 0, 0⟩) (l.code 25 (by decide)) (l.code 26 (by decide)) (word_continues 25 (by decide)) (word_noRaise 25 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v25,_,r25,a25,s25⟩ := step25 u cur snap
    have h25 := Recorded.noData (P := P) r25 det cur (op := listing.op 25)
      (l.code 25 (by decide)) (l.planAt 25 (by decide))
      (word_continues 25 (by decide)).ne (word_noRaise 25 (by decide)) rfl
    exact ⟨v25,r25,a25,(by dsimp only [atSnap]; exact s25),h25⟩
  obtain ⟨v25,r25,a25,s25,h25⟩ := part25 (after24 img t lo24 hi24) v24 a24 s24
  have run25 := run24.append r25
  have log25 := log24.append h25
  clear part25 run24 r25 log24 h25 a24 s24
  have part26 (a : StateSnap)
      (span26 : SpanAt P (a.sp + BitVec.ofInt 64 (32)) 16 8)
      (stack26 : stackOK a.sp 31)
      (perm26 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (32)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo26 hi26)) :
      RecordedContractN plan E P 1 (site img 26) (site img 27)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 21 lo26).setIfInBounds 22 hi26), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem26Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (32))) (lo := lo26) (hi := hi26)
      ⟨1, 4, 22, 31, 21⟩ (l.code 26 (by decide)) (l.code 27 (by decide))
      (word_continues 26 (by decide)) (word_noRaise 26 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack26 perm26
    have mem26 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 21 lo26).setIfInBounds 22 hi26), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (32)) (b := (a.sp + BitVec.ofInt 64 (32)))
      (l.planAt 26 (by decide)) det (l.code 26 (by decide))
      (word_continues 26 (by decide)) (word_noRaise 26 (by decide)) rfl
      rfl stack26 (by decide) span26 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo26 hi26),perm26⟩ mem26Timed
    obtain ⟨v26,r26,a26,s26,h26⟩ := mem26 u cur snap
    exact ⟨v26,r26,a26,s26,h26⟩
  obtain ⟨v26,r26,a26,s26,h26⟩ := part26 (after25 img t lo24 hi24) span26 stack26 perm26 v25 a25 s25
  have run26 := run25.append r26
  have log26 := log25.append h26
  clear part26 run25 r26 log25 h26 a25 s25
  have part27 (a : StateSnap)
      (span27 : SpanAt P a.sp 16 8)
      (stack27 : stackOK a.sp 31)
      (perm27 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo27 hi27)) :
      RecordedContractN plan E P 1 (site img 27) (site img 28)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo27).setIfInBounds 30 hi27), (a.sp + BitVec.ofInt 64 (48)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem27Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo27) (hi := hi27)
      ⟨1, 6, 30, 31, 29⟩ (l.code 27 (by decide)) (l.code 28 (by decide))
      (word_continues 27 (by decide)) (word_noRaise 27 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack27 rfl) perm27
    have mem27 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo27).setIfInBounds 30 hi27), (a.sp + BitVec.ofInt 64 (48)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 27 (by decide)) det (l.code 27 (by decide))
      (word_continues 27 (by decide)) (word_noRaise 27 (by decide)) rfl
      (BitVec.add_zero a.sp) stack27 (by decide) span27 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo27 hi27),perm27⟩ mem27Timed
    obtain ⟨v27,r27,a27,s27,h27⟩ := mem27 u cur snap
    exact ⟨v27,r27,a27,s27,h27⟩
  obtain ⟨v27,r27,a27,s27,h27⟩ := part27 (after26 img t lo24 hi24 lo26 hi26) span27 stack27 perm27 v26 a26 s26
  have run27 := run26.append r27
  have log27 := log26.append h27
  clear part27 run26 r27 log26 h27 a26 s26
  exact ⟨v27,run27,a27,s27,log27⟩

end path1

namespace path2
def after11 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after12 (img : Image) (t : StateSnap) : StateSnap :=
  (⟨((after11 img t)).g, ((after11 img t)).sp, ((after11 img t)).fl, patch ((after11 img t)).V (((baseOf ((after11 img t)).g ((after11 img t)).sp 0 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr ((after11 img t)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after13 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after12 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after12 img t).g)).1, (after12 img t).sp, (after12 img t).fl, (after12 img t).V⟩

def after14 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after13 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after13 img t).g)).1, (after13 img t).sp, (after13 img t).fl, (after13 img t).V⟩

def after15 (img : Image) (t : StateSnap) (d15 : BitVec 64) : StateSnap :=
  (⟨(((after14 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d15)))), ((after14 img t)).sp, ((after14 img t)).fl, ((after14 img t)).V⟩ : StateSnap)

def after16 (img : Image) (t : StateSnap) (d15 : BitVec 64) (d16 : BitVec 64) : StateSnap :=
  (⟨(((after15 img t d15)).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d16)))), ((after15 img t d15)).sp, ((after15 img t d15)).fl, ((after15 img t d15)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d15 : BitVec 64) (d16 : BitVec 64) : StateSnap := (after16 img t d15 d16)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d15 : BitVec 64) (d16 : BitVec 64)
    (guard11 : cbzIsZero 1 0 t.g = false)
    (span12 : SpanAt P ((baseOf ((after11 img t)).g ((after11 img t)).sp 0 + BitVec.ofInt 64 (0))) 1 1)
    (perm12 : WriteNormalOK E s ((baseOf ((after11 img t)).g ((after11 img t)).sp 0 + BitVec.ofInt 64 (0))) 1)
    (span15 : SpanAt P ((baseOf ((after14 img t)).g ((after14 img t)).sp 21 + BitVec.ofInt 64 (0))) 8 8)
    (perm15 : ReadOK s (after14 img t).V ((baseOf ((after14 img t)).g ((after14 img t)).sp 21 + BitVec.ofInt 64 (0))) 8 d15)
    (span16 : SpanAt P ((baseOf ((after15 img t d15)).g ((after15 img t d15)).sp 19 + BitVec.ofInt 64 (8))) 8 8)
    (perm16 : ReadOK s (after15 img t d15).V ((baseOf ((after15 img t d15)).g ((after15 img t d15)).sp 19 + BitVec.ofInt 64 (8))) 8 d16) :
    RecordedContractN plan E P 6 (site img 11) (site img 17)
      (atSnap s t) (atSnap s (out img t d15 d16)) := by
  intro u cur snap
  have part11 (a : StateSnap)
      (guard11 : cbzIsZero 1 0 a.g = false) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v11,r11,a11,s11,h11⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 11 24 ⟨1, 13, 0⟩ false rfl edge11 cur snap guard11
    exact ⟨v11,r11,a11,s11,h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 t guard11 u cur snap
  clear part11
  have part12 (a : StateSnap)
      (span12 : SpanAt P ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 1 1)
      (perm12 : WriteNormalOK E s ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 1) :
      RecordedContractN plan E P 1 (site img 12) (site img 13)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem12Timed := stepStrbUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) ⟨0,0,31⟩
      ((l).code 12 (by decide)) ((l).code 13 (by decide))
      (word_continues 12 (by decide)) (word_noRaise 12 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (perm12).toWriteOK
    have mem12 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 0) (ix := none) (wr := true)
      (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))))
      ((l).planAt 12 (by decide)) (det) ((l).code 12 (by decide))
      (word_continues 12 (by decide)) (word_noRaise 12 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span12) (perm12) mem12Timed
    obtain ⟨v12,r12,a12,s12,h12⟩ := mem12 u cur snap
    exact ⟨v12,r12,a12,s12,h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 (after11 img t) span12 perm12 v11 a11 s11
  have run12 := r11.append r12
  have log12 := h11.append h12
  clear part12 r11 r12 h11 h12 a11 s11
  have part13 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 13) (site img 14)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step13 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 20⟩) (l.code 13 (by decide)) (l.code 14 (by decide)) (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v13,_,r13,a13,s13⟩ := step13 u cur snap
    have h13 := Recorded.noData (P := P) r13 det cur (op := listing.op 13)
      (l.code 13 (by decide)) (l.planAt 13 (by decide))
      (word_continues 13 (by decide)).ne (word_noRaise 13 (by decide)) rfl
    exact ⟨v13,r13,a13,(by dsimp only [atSnap]; exact s13),h13⟩
  obtain ⟨v13,r13,a13,s13,h13⟩ := part13 (after12 img t) v12 a12 s12
  have run13 := run12.append r13
  have log13 := log12.append h13
  clear part13 run12 r13 log12 h13 a12 s12
  have part14 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 14) (site img 15)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step14 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 19, 0, 31, 1⟩) (l.code 14 (by decide)) (l.code 15 (by decide)) (word_continues 14 (by decide)) (word_noRaise 14 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v14,_,r14,a14,s14⟩ := step14 u cur snap
    have h14 := Recorded.noData (P := P) r14 det cur (op := listing.op 14)
      (l.code 14 (by decide)) (l.planAt 14 (by decide))
      (word_continues 14 (by decide)).ne (word_noRaise 14 (by decide)) rfl
    exact ⟨v14,r14,a14,(by dsimp only [atSnap]; exact s14),h14⟩
  obtain ⟨v14,r14,a14,s14,h14⟩ := part14 (after13 img t) v13 a13 s13
  have run14 := run13.append r14
  have log14 := log13.append h14
  clear part14 run13 r14 log13 h14 a13 s13
  have part15 (a : StateSnap)
      (span15 : SpanAt P ((baseOf (a).g (a).sp 21 + BitVec.ofInt 64 (0))) 8 8)
      (perm15 : ReadOK s a.V ((baseOf (a).g (a).sp 21 + BitVec.ofInt 64 (0))) 8 d15) :
      RecordedContractN plan E P 1 (site img 15) (site img 16)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d15)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem15Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 21 + BitVec.ofInt 64 (0)))) ⟨1,0,21,0⟩ (d15)
      ((l).code 15 (by decide)) ((l).code 16 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm15) (beq_iff_eq.mpr (span15).aligned)
    have mem15 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d15)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 21) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 21 + BitVec.ofInt 64 (0))))
      ((l).planAt 15 (by decide)) (det) ((l).code 15 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span15) ⟨rfl,(d15),(perm15)⟩ mem15Timed
    obtain ⟨v15,r15,a15,s15,h15⟩ := mem15 u cur snap
    exact ⟨v15,r15,a15,s15,h15⟩
  obtain ⟨v15,r15,a15,s15,h15⟩ := part15 (after14 img t) span15 perm15 v14 a14 s14
  have run15 := run14.append r15
  have log15 := log14.append h15
  clear part15 run14 r15 log14 h15 a14 s14
  have part16 (a : StateSnap)
      (span16 : SpanAt P ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8))) 8 8)
      (perm16 : ReadOK s a.V ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8))) 8 d16) :
      RecordedContractN plan E P 1 (site img 16) (site img 17)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d16)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem16Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8)))) ⟨1,1,19,2⟩ (d16)
      ((l).code 16 (by decide)) ((l).code 17 (by decide))
      (word_continues 16 (by decide)) (word_noRaise 16 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm16) (beq_iff_eq.mpr (span16).aligned)
    have mem16 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d16)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 19) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8))))
      ((l).planAt 16 (by decide)) (det) ((l).code 16 (by decide))
      (word_continues 16 (by decide)) (word_noRaise 16 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span16) ⟨rfl,(d16),(perm16)⟩ mem16Timed
    obtain ⟨v16,r16,a16,s16,h16⟩ := mem16 u cur snap
    exact ⟨v16,r16,a16,s16,h16⟩
  obtain ⟨v16,r16,a16,s16,h16⟩ := part16 (after15 img t d15) span16 perm16 v15 a15 s15
  have run16 := run15.append r16
  have log16 := log15.append h16
  clear part16 run15 r16 log15 h16 a15 s15
  exact ⟨v16,run16,a16,s16,log16⟩

end path2

namespace path3
def after18 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g, t.sp, t.fl, patch t.V ((baseOf t.g t.sp 21) + BitVec.ofInt 64 (0)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr t.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (IsaWitness.Release.Export.KitL1.onGpr t.g))).extractLsb' (8 * j) 8)⟩

def after19 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after18 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) (after18 img t).g), (after18 img t).sp, (after18 img t).fl, (after18 img t).V⟩

def after20 (img : Image) (t : StateSnap) (lo20 : BitVec 64) (hi20 : BitVec 64) : StateSnap :=
  ⟨(((after19 img t).g.setIfInBounds 19 lo20).setIfInBounds 20 hi20), (after19 img t).sp, (after19 img t).fl, (after19 img t).V⟩

def after21 (img : Image) (t : StateSnap) (lo20 : BitVec 64) (hi20 : BitVec 64) (lo21 : BitVec 64) (hi21 : BitVec 64) : StateSnap :=
  ⟨(((after20 img t lo20 hi20).g.setIfInBounds 21 lo21).setIfInBounds 22 hi21), (after20 img t lo20 hi20).sp, (after20 img t lo20 hi20).fl, (after20 img t lo20 hi20).V⟩

def after22 (img : Image) (t : StateSnap) (lo20 : BitVec 64) (hi20 : BitVec 64) (lo21 : BitVec 64) (hi21 : BitVec 64) (lo22 : BitVec 64) (hi22 : BitVec 64) : StateSnap :=
  ⟨(((after21 img t lo20 hi20 lo21 hi21).g.setIfInBounds 29 lo22).setIfInBounds 30 hi22), ((after21 img t lo20 hi20 lo21 hi21).sp + BitVec.ofInt 64 (48)), (after21 img t lo20 hi20 lo21 hi21).fl, (after21 img t lo20 hi20 lo21 hi21).V⟩

def out (img : Image) (t : StateSnap) (lo20 : BitVec 64) (hi20 : BitVec 64) (lo21 : BitVec 64) (hi21 : BitVec 64) (lo22 : BitVec 64) (hi22 : BitVec 64) : StateSnap := (after22 img t lo20 hi20 lo21 hi21 lo22 hi22)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo20 : BitVec 64) (hi20 : BitVec 64) (lo21 : BitVec 64) (hi21 : BitVec 64) (lo22 : BitVec 64) (hi22 : BitVec 64)
    (span18 : SpanAt P ((baseOf t.g t.sp 21) + BitVec.ofInt 64 (0)) 16 8)
    (perm18 : WriteNormalOK E s ((baseOf t.g t.sp 21) + BitVec.ofInt 64 (0)) 16)
    (span20 : SpanAt P ((after19 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack20 : stackOK (after19 img t).sp 31)
    (perm20 : ReadOK s (after19 img t).V ((after19 img t).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo20 hi20))
    (span21 : SpanAt P ((after20 img t lo20 hi20).sp + BitVec.ofInt 64 (32)) 16 8)
    (stack21 : stackOK (after20 img t lo20 hi20).sp 31)
    (perm21 : ReadOK s (after20 img t lo20 hi20).V ((after20 img t lo20 hi20).sp + BitVec.ofInt 64 (32)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo21 hi21))
    (span22 : SpanAt P (after21 img t lo20 hi20 lo21 hi21).sp 16 8)
    (stack22 : stackOK (after21 img t lo20 hi20 lo21 hi21).sp 31)
    (perm22 : ReadOK s (after21 img t lo20 hi20 lo21 hi21).V (after21 img t lo20 hi20 lo21 hi21).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo22 hi22)) :
    RecordedContractN plan E P 5 (site img 18) (site img 23)
      (atSnap s t) (atSnap s (out img t lo20 hi20 lo21 hi21 lo22 hi22)) := by
  intro u cur snap
  have part18 (a : StateSnap)
      (span18 : SpanAt P ((baseOf a.g a.sp 21) + BitVec.ofInt 64 (0)) 16 8)
      (perm18 : WriteNormalOK E s ((baseOf a.g a.sp 21) + BitVec.ofInt 64 (0)) 16) :
      RecordedContractN plan E P 1 (site img 18) (site img 19)
        (atSnap s a) (atSnap s (⟨a.g, a.sp, a.fl, patch a.V ((baseOf a.g a.sp 21) + BitVec.ofInt 64 (0)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) := by
    intro u cur snap
    have mem18Timed := stepStpXHalfTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := ((baseOf a.g a.sp 21) + BitVec.ofInt 64 (0)))
      ⟨1, 0, 22, 21, 20⟩ (l.code 18 (by decide)) (l.code 19 (by decide))
      (word_continues 18 (by decide)) (word_noRaise 18 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl (fun h => absurd h (by decide)) perm18 (beq_iff_eq.mpr span18.aligned)
    have mem18 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨a.g, a.sp, a.fl, patch a.V ((baseOf a.g a.sp 21) + BitVec.ofInt 64 (0)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) (rn := 21) (ix := none) (wr := true)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := ((baseOf a.g a.sp 21) + BitVec.ofInt 64 (0)))
      (l.planAt 18 (by decide)) det (l.code 18 (by decide))
      (word_continues 18 (by decide)) (word_noRaise 18 (by decide)) rfl
      rfl (fun h => absurd h (by decide)) (by decide) span18 perm18 mem18Timed
    obtain ⟨v18,r18,a18,s18,h18⟩ := mem18 u cur snap
    exact ⟨v18,r18,a18,s18,h18⟩
  obtain ⟨v18,r18,a18,s18,h18⟩ := part18 t span18 perm18 u cur snap
  clear part18
  have part19 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 19) (site img 20)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step19 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 1, 0⟩) (l.code 19 (by decide)) (l.code 20 (by decide)) (word_continues 19 (by decide)) (word_noRaise 19 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v19,_,r19,a19,s19⟩ := step19 u cur snap
    have h19 := Recorded.noData (P := P) r19 det cur (op := listing.op 19)
      (l.code 19 (by decide)) (l.planAt 19 (by decide))
      (word_continues 19 (by decide)).ne (word_noRaise 19 (by decide)) rfl
    exact ⟨v19,r19,a19,(by dsimp only [atSnap]; exact s19),h19⟩
  obtain ⟨v19,r19,a19,s19,h19⟩ := part19 (after18 img t) v18 a18 s18
  have run19 := r18.append r19
  have log19 := h18.append h19
  clear part19 r18 r19 h18 h19 a18 s18
  have part20 (a : StateSnap)
      (span20 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack20 : stackOK a.sp 31)
      (perm20 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo20 hi20)) :
      RecordedContractN plan E P 1 (site img 20) (site img 21)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo20).setIfInBounds 20 hi20), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem20Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo20) (hi := hi20)
      ⟨1, 2, 20, 31, 19⟩ (l.code 20 (by decide)) (l.code 21 (by decide))
      (word_continues 20 (by decide)) (word_noRaise 20 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack20 perm20
    have mem20 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo20).setIfInBounds 20 hi20), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 20 (by decide)) det (l.code 20 (by decide))
      (word_continues 20 (by decide)) (word_noRaise 20 (by decide)) rfl
      rfl stack20 (by decide) span20 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo20 hi20),perm20⟩ mem20Timed
    obtain ⟨v20,r20,a20,s20,h20⟩ := mem20 u cur snap
    exact ⟨v20,r20,a20,s20,h20⟩
  obtain ⟨v20,r20,a20,s20,h20⟩ := part20 (after19 img t) span20 stack20 perm20 v19 a19 s19
  have run20 := run19.append r20
  have log20 := log19.append h20
  clear part20 run19 r20 log19 h20 a19 s19
  have part21 (a : StateSnap)
      (span21 : SpanAt P (a.sp + BitVec.ofInt 64 (32)) 16 8)
      (stack21 : stackOK a.sp 31)
      (perm21 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (32)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo21 hi21)) :
      RecordedContractN plan E P 1 (site img 21) (site img 22)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 21 lo21).setIfInBounds 22 hi21), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem21Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (32))) (lo := lo21) (hi := hi21)
      ⟨1, 4, 22, 31, 21⟩ (l.code 21 (by decide)) (l.code 22 (by decide))
      (word_continues 21 (by decide)) (word_noRaise 21 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack21 perm21
    have mem21 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 21 lo21).setIfInBounds 22 hi21), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (32)) (b := (a.sp + BitVec.ofInt 64 (32)))
      (l.planAt 21 (by decide)) det (l.code 21 (by decide))
      (word_continues 21 (by decide)) (word_noRaise 21 (by decide)) rfl
      rfl stack21 (by decide) span21 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo21 hi21),perm21⟩ mem21Timed
    obtain ⟨v21,r21,a21,s21,h21⟩ := mem21 u cur snap
    exact ⟨v21,r21,a21,s21,h21⟩
  obtain ⟨v21,r21,a21,s21,h21⟩ := part21 (after20 img t lo20 hi20) span21 stack21 perm21 v20 a20 s20
  have run21 := run20.append r21
  have log21 := log20.append h21
  clear part21 run20 r21 log20 h21 a20 s20
  have part22 (a : StateSnap)
      (span22 : SpanAt P a.sp 16 8)
      (stack22 : stackOK a.sp 31)
      (perm22 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo22 hi22)) :
      RecordedContractN plan E P 1 (site img 22) (site img 23)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo22).setIfInBounds 30 hi22), (a.sp + BitVec.ofInt 64 (48)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem22Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo22) (hi := hi22)
      ⟨1, 6, 30, 31, 29⟩ (l.code 22 (by decide)) (l.code 23 (by decide))
      (word_continues 22 (by decide)) (word_noRaise 22 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack22 rfl) perm22
    have mem22 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo22).setIfInBounds 30 hi22), (a.sp + BitVec.ofInt 64 (48)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 22 (by decide)) det (l.code 22 (by decide))
      (word_continues 22 (by decide)) (word_noRaise 22 (by decide)) rfl
      (BitVec.add_zero a.sp) stack22 (by decide) span22 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo22 hi22),perm22⟩ mem22Timed
    obtain ⟨v22,r22,a22,s22,h22⟩ := mem22 u cur snap
    exact ⟨v22,r22,a22,s22,h22⟩
  obtain ⟨v22,r22,a22,s22,h22⟩ := part22 (after21 img t lo20 hi20 lo21 hi21) span22 stack22 perm22 v21 a21 s21
  have run22 := run21.append r22
  have log22 := log21.append h22
  clear part22 run21 r22 log21 h22 a21 s21
  exact ⟨v22,run22,a22,s22,log22⟩

end path3

end CertiFFI.Card.Tests.SetText.Wrong2.Steps.set_text
end
