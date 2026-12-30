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
namespace CertiFFI.Card.Tests.SetText.Wrong1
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
  | 6 => .orr ⟨1, 0, 2, 0, 31, 21⟩
  | 7 => .orr ⟨1, 0, 0, 0, 31, 20⟩
  | 8 => .ldrU ⟨1, 0, 19, 2⟩
  | 9 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 10 => .blr ⟨2⟩
  | 11 => .orr ⟨1, 0, 0, 0, 31, 22⟩
  | 12 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 13 => .strbU ⟨0, 22, 31⟩
  | 14 => .ldrU ⟨1, 0, 20, 1⟩
  | 15 => .ldrU ⟨1, 1, 19, 2⟩
  | 16 => .blr ⟨2⟩
  | 17 => .stp ⟨1, 0, 21, 20, 22⟩
  | 18 => .movz ⟨0, 0, 1, 0⟩
  | 19 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 20 => .ldp ⟨1, 4, 22, 31, 21⟩
  | 21 => .ldpPost ⟨1, 6, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 23
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xaa0103f3, 0xaa0203e1, 0xa9025bf5, 0xaa0203f5, 0xaa0003f4, 0xf9400262, 0xaa1303e0, 0xd63f0040, 0xaa0003f6, 0xaa1303e0, 0x390002df, 0xf9400281, 0xf9400662, 0xd63f0040, 0xa9005696, 0x52800020, 0xa94153f3, 0xa9425bf5, 0xa8c37bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 5 then 8 else if i = 8 then 8 else if i = 14 then 8 else if i = 15 then 8 else if i = 17 then 8 else if i = 19 then 8 else if i = 20 then 8 else if i = 21 then 8 else 1
abbrev site (img : Image) := Layout.pc img.set_textPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.set_textPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).set_textPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x310) (by decide +kernel) page low h (by decide +kernel)

end Steps.set_text

end CertiFFI.Card.Tests.SetText.Wrong1

namespace CertiFFI.Card.Tests.SetText.Wrong1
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

end CertiFFI.Card.Tests.SetText.Wrong1

namespace CertiFFI.Card.Tests.SetText.Wrong1.Steps.set_text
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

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
  ⟨(after5 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 21⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 21⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t).g)).1, (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after6 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t).g)).1, (after6 img t).sp, (after6 img t).fl, (after6 img t).V⟩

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
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 21⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 21⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step6 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 2, 0, 31, 21⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 20⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step7 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 20⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 22⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 22⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after12 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after11 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 19, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after11 img t).g)).1, (after11 img t).sp, (after11 img t).fl, (after11 img t).V⟩

def after13 (img : Image) (t : StateSnap) : StateSnap :=
  (⟨((after12 img t)).g, ((after12 img t)).sp, ((after12 img t)).fl, patch ((after12 img t)).V (((baseOf ((after12 img t)).g ((after12 img t)).sp 22 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr ((after12 img t)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after14 (img : Image) (t : StateSnap) (d14 : BitVec 64) : StateSnap :=
  (⟨(((after13 img t)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d14)))), ((after13 img t)).sp, ((after13 img t)).fl, ((after13 img t)).V⟩ : StateSnap)

def after15 (img : Image) (t : StateSnap) (d14 : BitVec 64) (d15 : BitVec 64) : StateSnap :=
  (⟨(((after14 img t d14)).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d15)))), ((after14 img t d14)).sp, ((after14 img t d14)).fl, ((after14 img t d14)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d14 : BitVec 64) (d15 : BitVec 64) : StateSnap := (after15 img t d14 d15)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d14 : BitVec 64) (d15 : BitVec 64)
    (span13 : SpanAt P ((baseOf ((after12 img t)).g ((after12 img t)).sp 22 + BitVec.ofInt 64 (0))) 1 1)
    (perm13 : WriteNormalOK E s ((baseOf ((after12 img t)).g ((after12 img t)).sp 22 + BitVec.ofInt 64 (0))) 1)
    (span14 : SpanAt P ((baseOf ((after13 img t)).g ((after13 img t)).sp 20 + BitVec.ofInt 64 (0))) 8 8)
    (perm14 : ReadOK s (after13 img t).V ((baseOf ((after13 img t)).g ((after13 img t)).sp 20 + BitVec.ofInt 64 (0))) 8 d14)
    (span15 : SpanAt P ((baseOf ((after14 img t d14)).g ((after14 img t d14)).sp 19 + BitVec.ofInt 64 (8))) 8 8)
    (perm15 : ReadOK s (after14 img t d14).V ((baseOf ((after14 img t d14)).g ((after14 img t d14)).sp 19 + BitVec.ofInt 64 (8))) 8 d15) :
    RecordedContractN plan E P 5 (site img 11) (site img 16)
      (atSnap s t) (atSnap s (out img t d14 d15)) := by
  intro u cur snap
  have part11 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 22⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 22⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step11 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 22⟩) (l.code 11 (by decide)) (l.code 12 (by decide)) (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v11,_,r11,a11,s11⟩ := step11 u cur snap
    have h11 := Recorded.noData (P := P) r11 det cur (op := listing.op 11)
      (l.code 11 (by decide)) (l.planAt 11 (by decide))
      (word_continues 11 (by decide)).ne (word_noRaise 11 (by decide)) rfl
    exact ⟨v11,r11,a11,(by dsimp only [atSnap]; exact s11),h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 t u cur snap
  clear part11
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
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 (after11 img t) v11 a11 s11
  have run12 := r11.append r12
  have log12 := h11.append h12
  clear part12 r11 r12 h11 h12 a11 s11
  have part13 (a : StateSnap)
      (span13 : SpanAt P ((baseOf (a).g (a).sp 22 + BitVec.ofInt 64 (0))) 1 1)
      (perm13 : WriteNormalOK E s ((baseOf (a).g (a).sp 22 + BitVec.ofInt 64 (0))) 1) :
      RecordedContractN plan E P 1 (site img 13) (site img 14)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 22 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem13Timed := stepStrbUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 22 + BitVec.ofInt 64 (0)))) ⟨0,22,31⟩
      ((l).code 13 (by decide)) ((l).code 14 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (perm13).toWriteOK
    have mem13 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 22 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 22) (ix := none) (wr := true)
      (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 22 + BitVec.ofInt 64 (0))))
      ((l).planAt 13 (by decide)) (det) ((l).code 13 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span13) (perm13) mem13Timed
    obtain ⟨v13,r13,a13,s13,h13⟩ := mem13 u cur snap
    exact ⟨v13,r13,a13,s13,h13⟩
  obtain ⟨v13,r13,a13,s13,h13⟩ := part13 (after12 img t) span13 perm13 v12 a12 s12
  have run13 := run12.append r13
  have log13 := log12.append h13
  clear part13 run12 r13 log12 h13 a12 s12
  have part14 (a : StateSnap)
      (span14 : SpanAt P ((baseOf (a).g (a).sp 20 + BitVec.ofInt 64 (0))) 8 8)
      (perm14 : ReadOK s a.V ((baseOf (a).g (a).sp 20 + BitVec.ofInt 64 (0))) 8 d14) :
      RecordedContractN plan E P 1 (site img 14) (site img 15)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d14)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem14Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 20 + BitVec.ofInt 64 (0)))) ⟨1,0,20,1⟩ (d14)
      ((l).code 14 (by decide)) ((l).code 15 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm14) (beq_iff_eq.mpr (span14).aligned)
    have mem14 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d14)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 20) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 20 + BitVec.ofInt 64 (0))))
      ((l).planAt 14 (by decide)) (det) ((l).code 14 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span14) ⟨rfl,(d14),(perm14)⟩ mem14Timed
    obtain ⟨v14,r14,a14,s14,h14⟩ := mem14 u cur snap
    exact ⟨v14,r14,a14,s14,h14⟩
  obtain ⟨v14,r14,a14,s14,h14⟩ := part14 (after13 img t) span14 perm14 v13 a13 s13
  have run14 := run13.append r14
  have log14 := log13.append h14
  clear part14 run13 r14 log13 h14 a13 s13
  have part15 (a : StateSnap)
      (span15 : SpanAt P ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8))) 8 8)
      (perm15 : ReadOK s a.V ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8))) 8 d15) :
      RecordedContractN plan E P 1 (site img 15) (site img 16)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d15)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem15Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8)))) ⟨1,1,19,2⟩ (d15)
      ((l).code 15 (by decide)) ((l).code 16 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm15) (beq_iff_eq.mpr (span15).aligned)
    have mem15 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d15)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 19) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8))))
      ((l).planAt 15 (by decide)) (det) ((l).code 15 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span15) ⟨rfl,(d15),(perm15)⟩ mem15Timed
    obtain ⟨v15,r15,a15,s15,h15⟩ := mem15 u cur snap
    exact ⟨v15,r15,a15,s15,h15⟩
  obtain ⟨v15,r15,a15,s15,h15⟩ := part15 (after14 img t d14) span15 perm15 v14 a14 s14
  have run15 := run14.append r15
  have log15 := log14.append h15
  clear part15 run14 r15 log14 h15 a14 s14
  exact ⟨v15,run15,a15,s15,log15⟩

end path1

namespace path2
def after17 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g, t.sp, t.fl, patch t.V ((baseOf t.g t.sp 20) + BitVec.ofInt 64 (0)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (IsaWitness.Release.Export.KitL1.onGpr t.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (IsaWitness.Release.Export.KitL1.onGpr t.g))).extractLsb' (8 * j) 8)⟩

def after18 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after17 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) (after17 img t).g), (after17 img t).sp, (after17 img t).fl, (after17 img t).V⟩

def after19 (img : Image) (t : StateSnap) (lo19 : BitVec 64) (hi19 : BitVec 64) : StateSnap :=
  ⟨(((after18 img t).g.setIfInBounds 19 lo19).setIfInBounds 20 hi19), (after18 img t).sp, (after18 img t).fl, (after18 img t).V⟩

def after20 (img : Image) (t : StateSnap) (lo19 : BitVec 64) (hi19 : BitVec 64) (lo20 : BitVec 64) (hi20 : BitVec 64) : StateSnap :=
  ⟨(((after19 img t lo19 hi19).g.setIfInBounds 21 lo20).setIfInBounds 22 hi20), (after19 img t lo19 hi19).sp, (after19 img t lo19 hi19).fl, (after19 img t lo19 hi19).V⟩

def after21 (img : Image) (t : StateSnap) (lo19 : BitVec 64) (hi19 : BitVec 64) (lo20 : BitVec 64) (hi20 : BitVec 64) (lo21 : BitVec 64) (hi21 : BitVec 64) : StateSnap :=
  ⟨(((after20 img t lo19 hi19 lo20 hi20).g.setIfInBounds 29 lo21).setIfInBounds 30 hi21), ((after20 img t lo19 hi19 lo20 hi20).sp + BitVec.ofInt 64 (48)), (after20 img t lo19 hi19 lo20 hi20).fl, (after20 img t lo19 hi19 lo20 hi20).V⟩

def out (img : Image) (t : StateSnap) (lo19 : BitVec 64) (hi19 : BitVec 64) (lo20 : BitVec 64) (hi20 : BitVec 64) (lo21 : BitVec 64) (hi21 : BitVec 64) : StateSnap := (after21 img t lo19 hi19 lo20 hi20 lo21 hi21)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo19 : BitVec 64) (hi19 : BitVec 64) (lo20 : BitVec 64) (hi20 : BitVec 64) (lo21 : BitVec 64) (hi21 : BitVec 64)
    (span17 : SpanAt P ((baseOf t.g t.sp 20) + BitVec.ofInt 64 (0)) 16 8)
    (perm17 : WriteNormalOK E s ((baseOf t.g t.sp 20) + BitVec.ofInt 64 (0)) 16)
    (span19 : SpanAt P ((after18 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack19 : stackOK (after18 img t).sp 31)
    (perm19 : ReadOK s (after18 img t).V ((after18 img t).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo19 hi19))
    (span20 : SpanAt P ((after19 img t lo19 hi19).sp + BitVec.ofInt 64 (32)) 16 8)
    (stack20 : stackOK (after19 img t lo19 hi19).sp 31)
    (perm20 : ReadOK s (after19 img t lo19 hi19).V ((after19 img t lo19 hi19).sp + BitVec.ofInt 64 (32)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo20 hi20))
    (span21 : SpanAt P (after20 img t lo19 hi19 lo20 hi20).sp 16 8)
    (stack21 : stackOK (after20 img t lo19 hi19 lo20 hi20).sp 31)
    (perm21 : ReadOK s (after20 img t lo19 hi19 lo20 hi20).V (after20 img t lo19 hi19 lo20 hi20).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo21 hi21)) :
    RecordedContractN plan E P 5 (site img 17) (site img 22)
      (atSnap s t) (atSnap s (out img t lo19 hi19 lo20 hi20 lo21 hi21)) := by
  intro u cur snap
  have part17 (a : StateSnap)
      (span17 : SpanAt P ((baseOf a.g a.sp 20) + BitVec.ofInt 64 (0)) 16 8)
      (perm17 : WriteNormalOK E s ((baseOf a.g a.sp 20) + BitVec.ofInt 64 (0)) 16) :
      RecordedContractN plan E P 1 (site img 17) (site img 18)
        (atSnap s a) (atSnap s (⟨a.g, a.sp, a.fl, patch a.V ((baseOf a.g a.sp 20) + BitVec.ofInt 64 (0)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) := by
    intro u cur snap
    have mem17Timed := stepStpXHalfTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := ((baseOf a.g a.sp 20) + BitVec.ofInt 64 (0)))
      ⟨1, 0, 21, 20, 22⟩ (l.code 17 (by decide)) (l.code 18 (by decide))
      (word_continues 17 (by decide)) (word_noRaise 17 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl (fun h => absurd h (by decide)) perm17 (beq_iff_eq.mpr span17.aligned)
    have mem17 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨a.g, a.sp, a.fl, patch a.V ((baseOf a.g a.sp 20) + BitVec.ofInt 64 (0)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 22 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 21 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) (rn := 20) (ix := none) (wr := true)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := ((baseOf a.g a.sp 20) + BitVec.ofInt 64 (0)))
      (l.planAt 17 (by decide)) det (l.code 17 (by decide))
      (word_continues 17 (by decide)) (word_noRaise 17 (by decide)) rfl
      rfl (fun h => absurd h (by decide)) (by decide) span17 perm17 mem17Timed
    obtain ⟨v17,r17,a17,s17,h17⟩ := mem17 u cur snap
    exact ⟨v17,r17,a17,s17,h17⟩
  obtain ⟨v17,r17,a17,s17,h17⟩ := part17 t span17 perm17 u cur snap
  clear part17
  have part18 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 18) (site img 19)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step18 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 1, 0⟩) (l.code 18 (by decide)) (l.code 19 (by decide)) (word_continues 18 (by decide)) (word_noRaise 18 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v18,_,r18,a18,s18⟩ := step18 u cur snap
    have h18 := Recorded.noData (P := P) r18 det cur (op := listing.op 18)
      (l.code 18 (by decide)) (l.planAt 18 (by decide))
      (word_continues 18 (by decide)).ne (word_noRaise 18 (by decide)) rfl
    exact ⟨v18,r18,a18,(by dsimp only [atSnap]; exact s18),h18⟩
  obtain ⟨v18,r18,a18,s18,h18⟩ := part18 (after17 img t) v17 a17 s17
  have run18 := r17.append r18
  have log18 := h17.append h18
  clear part18 r17 r18 h17 h18 a17 s17
  have part19 (a : StateSnap)
      (span19 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack19 : stackOK a.sp 31)
      (perm19 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo19 hi19)) :
      RecordedContractN plan E P 1 (site img 19) (site img 20)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo19).setIfInBounds 20 hi19), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem19Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo19) (hi := hi19)
      ⟨1, 2, 20, 31, 19⟩ (l.code 19 (by decide)) (l.code 20 (by decide))
      (word_continues 19 (by decide)) (word_noRaise 19 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack19 perm19
    have mem19 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo19).setIfInBounds 20 hi19), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 19 (by decide)) det (l.code 19 (by decide))
      (word_continues 19 (by decide)) (word_noRaise 19 (by decide)) rfl
      rfl stack19 (by decide) span19 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo19 hi19),perm19⟩ mem19Timed
    obtain ⟨v19,r19,a19,s19,h19⟩ := mem19 u cur snap
    exact ⟨v19,r19,a19,s19,h19⟩
  obtain ⟨v19,r19,a19,s19,h19⟩ := part19 (after18 img t) span19 stack19 perm19 v18 a18 s18
  have run19 := run18.append r19
  have log19 := log18.append h19
  clear part19 run18 r19 log18 h19 a18 s18
  have part20 (a : StateSnap)
      (span20 : SpanAt P (a.sp + BitVec.ofInt 64 (32)) 16 8)
      (stack20 : stackOK a.sp 31)
      (perm20 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (32)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo20 hi20)) :
      RecordedContractN plan E P 1 (site img 20) (site img 21)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 21 lo20).setIfInBounds 22 hi20), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem20Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (32))) (lo := lo20) (hi := hi20)
      ⟨1, 4, 22, 31, 21⟩ (l.code 20 (by decide)) (l.code 21 (by decide))
      (word_continues 20 (by decide)) (word_noRaise 20 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack20 perm20
    have mem20 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 21 lo20).setIfInBounds 22 hi20), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (32)) (b := (a.sp + BitVec.ofInt 64 (32)))
      (l.planAt 20 (by decide)) det (l.code 20 (by decide))
      (word_continues 20 (by decide)) (word_noRaise 20 (by decide)) rfl
      rfl stack20 (by decide) span20 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo20 hi20),perm20⟩ mem20Timed
    obtain ⟨v20,r20,a20,s20,h20⟩ := mem20 u cur snap
    exact ⟨v20,r20,a20,s20,h20⟩
  obtain ⟨v20,r20,a20,s20,h20⟩ := part20 (after19 img t lo19 hi19) span20 stack20 perm20 v19 a19 s19
  have run20 := run19.append r20
  have log20 := log19.append h20
  clear part20 run19 r20 log19 h20 a19 s19
  have part21 (a : StateSnap)
      (span21 : SpanAt P a.sp 16 8)
      (stack21 : stackOK a.sp 31)
      (perm21 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo21 hi21)) :
      RecordedContractN plan E P 1 (site img 21) (site img 22)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo21).setIfInBounds 30 hi21), (a.sp + BitVec.ofInt 64 (48)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem21Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo21) (hi := hi21)
      ⟨1, 6, 30, 31, 29⟩ (l.code 21 (by decide)) (l.code 22 (by decide))
      (word_continues 21 (by decide)) (word_noRaise 21 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack21 rfl) perm21
    have mem21 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo21).setIfInBounds 30 hi21), (a.sp + BitVec.ofInt 64 (48)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 21 (by decide)) det (l.code 21 (by decide))
      (word_continues 21 (by decide)) (word_noRaise 21 (by decide)) rfl
      (BitVec.add_zero a.sp) stack21 (by decide) span21 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo21 hi21),perm21⟩ mem21Timed
    obtain ⟨v21,r21,a21,s21,h21⟩ := mem21 u cur snap
    exact ⟨v21,r21,a21,s21,h21⟩
  obtain ⟨v21,r21,a21,s21,h21⟩ := part21 (after20 img t lo19 hi19 lo20 hi20) span21 stack21 perm21 v20 a20 s20
  have run21 := run20.append r21
  have log21 := log20.append h21
  clear part21 run20 r21 log20 h21 a20 s20
  exact ⟨v21,run21,a21,s21,log21⟩

end path2

end CertiFFI.Card.Tests.SetText.Wrong1.Steps.set_text
end
