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
public import CertiFFI.Card.Walk.OpStepPre
public import CertiFFI.Card.Walk.OpStepBranch
public import CertiFFI.Card.Entry.CallSafety.SavePair

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.SettingValue
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  setting_valuePC : BitVec 64

def image : Image := ⟨0x100007f0⟩

namespace Steps.setting_value

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 124, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 4 => .ldrU ⟨1, 0, 0, 0⟩
  | 5 => .cbz ⟨1, 12, 0⟩
  | 6 => .orr ⟨1, 0, 1, 0, 31, 20⟩
  | 7 => .jump 3
  | 8 => .ldrPre ⟨1, 16, 19, 0⟩
  | 9 => .cbz ⟨1, 5, 0⟩
  | 10 => .orr ⟨1, 0, 20, 0, 31, 1⟩
  | 11 => .bl 8217
  | 12 => .cbnz ⟨0, 524284, 0⟩
  | 13 => .ldrU ⟨1, 1, 19, 0⟩
  | 14 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 15 => .ldpPost ⟨1, 4, 30, 31, 29⟩
  | 16 => .ret ⟨30⟩
  | 17 => .movz ⟨1, 0, 0, 0⟩
  | _ => .jump 67108860

def listing : Listing.Text where
  entry := 0
  count := 19
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xf9400000, 0xb4000180, 0xaa0103f4, 0x14000003, 0xf8410e60, 0xb40000a0, 0xaa1403e1, 0x94002019, 0x35ffff80, 0xf9400660, 0xa94153f3, 0xa8c27bfd, 0xd65f03c0, 0xd2800000, 0x17fffffc] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 4 then 8 else if i = 8 then 8 else if i = 13 then 8 else if i = 14 then 8 else if i = 15 then 8 else 1
abbrev site (img : Image) := Layout.pc img.setting_valuePC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.setting_valuePC listing width

def accessPlan := Layout.plan (fun _ => image.setting_valuePC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.setting_valuePC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.setting_value

end CertiFFI.Card.Tests.SettingValue

namespace CertiFFI.Card.Tests.SettingValue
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

end CertiFFI.Card.Tests.SettingValue

namespace CertiFFI.Card.Tests.SettingValue.Steps.setting_value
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(5, 17, 12#19), (9, 14, 5#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge5 : Loop.edgeOK listing 5 17 12#19 = true :=
  List.all_eq_true.mp edges_ok (5, 17, 12#19) (by decide)

theorem edge9 : Loop.edgeOK listing 9 14 5#19 = true :=
  List.all_eq_true.mp edges_ok (9, 14, 5#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 124, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g, (after1 img t).sp, (after1 img t).fl, patch (after1 img t).V ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g))).extractLsb' (8 * j) 8)⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after2 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t).g)).1, (after2 img t).sp, (after2 img t).fl, (after2 img t).V⟩

def after4 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (⟨(((after3 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), ((after3 img t)).sp, ((after3 img t)).fl, ((after3 img t)).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  { (after4 img t d4) with fl := none }

def after17 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after5 img t d4).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after5 img t d4).g), (after5 img t d4).sp, (after5 img t d4).fl, (after5 img t d4).V⟩

def after18 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  { (after17 img t d4) with fl := none }

def after14 (img : Image) (t : StateSnap) (d4 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) : StateSnap :=
  ⟨(((after18 img t d4).g.setIfInBounds 19 lo14).setIfInBounds 20 hi14), (after18 img t d4).sp, (after18 img t d4).fl, (after18 img t d4).V⟩

def after15 (img : Image) (t : StateSnap) (d4 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) (lo15 : BitVec 64) (hi15 : BitVec 64) : StateSnap :=
  ⟨(((after14 img t d4 lo14 hi14).g.setIfInBounds 29 lo15).setIfInBounds 30 hi15), ((after14 img t d4 lo14 hi14).sp + BitVec.ofInt 64 (32)), (after14 img t d4 lo14 hi14).fl, (after14 img t d4 lo14 hi14).V⟩

def out (img : Image) (t : StateSnap) (d4 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) (lo15 : BitVec 64) (hi15 : BitVec 64) : StateSnap := (after15 img t d4 lo14 hi14 lo15 hi15)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) (lo15 : BitVec 64) (hi15 : BitVec 64)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16)
    (span2 : SpanAt P ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack2 : stackOK (after1 img t).sp 31)
    (perm2 : WriteNormalOK E s ((after1 img t).sp + BitVec.ofInt 64 (16)) 16)
    (span4 : SpanAt P ((baseOf ((after3 img t)).g ((after3 img t)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm4 : ReadOK s (after3 img t).V ((baseOf ((after3 img t)).g ((after3 img t)).sp 0 + BitVec.ofInt 64 (0))) 8 d4)
    (guard5 : cbzIsZero 1 0 (after4 img t d4).g = true)
    (span14 : SpanAt P ((after18 img t d4).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack14 : stackOK (after18 img t d4).sp 31)
    (perm14 : ReadOK s (after18 img t d4).V ((after18 img t d4).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14))
    (span15 : SpanAt P (after14 img t d4 lo14 hi14).sp 16 8)
    (stack15 : stackOK (after14 img t d4 lo14 hi14).sp 31)
    (perm15 : ReadOK s (after14 img t d4 lo14 hi14).V (after14 img t d4 lo14 hi14).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo15 hi15)) :
    RecordedContractN plan E P 10 (site img 0) (site img 16)
      (atSnap s t) (atSnap s (out img t d4 lo14 hi14 lo15 hi15)) := by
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
  have part5 (a : StateSnap)
      (guard5 : cbzIsZero 1 0 a.g = true) :
      RecordedContractN plan E P 1 (site img 5) (site img 17)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v5,r5,a5,s5,h5⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 5 17 ⟨1, 12, 0⟩ true rfl edge5 cur snap guard5
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t d4) guard5 v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear part5 run4 r5 log4 h5 a4 s4
  have part17 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 17) (site img 18)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step17 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0⟩) (l.code 17 (by decide)) (l.code 18 (by decide)) (word_continues 17 (by decide)) (word_noRaise 17 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v17,_,r17,a17,s17⟩ := step17 u cur snap
    have h17 := Recorded.noData (P := P) r17 det cur (op := listing.op 17)
      (l.code 17 (by decide)) (l.planAt 17 (by decide))
      (word_continues 17 (by decide)).ne (word_noRaise 17 (by decide)) rfl
    exact ⟨v17,r17,a17,(by dsimp only [atSnap]; exact s17),h17⟩
  obtain ⟨v17,r17,a17,s17,h17⟩ := part17 (after5 img t d4) v5 a5 s5
  have run17 := run5.append r17
  have log17 := log5.append h17
  clear part17 run5 r17 log5 h17 a5 s5
  have part18 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 18) (site img 14)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq18 : Table.destination (Layout.pc (img.setting_valuePC) listing 18) 67108860 = Layout.pc (img.setting_valuePC) listing 14 :=
      jump_taken_eq (img.setting_valuePC) listing.entry 18 14 67108860 (by decide +kernel)
    obtain ⟨v18,r18,a18,s18,h18⟩ := Recorded.jump (P := P) good det 67108860
      (l.code 18 (by decide)) (l.code 14 (by decide)) (l.planAt 18 (by decide))
      (word_continues 18 (by decide)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by rw [eq18]; have := good.low _ _ (l.code 14 (by decide)); omega)
      eq18 cur snap
    exact ⟨v18,r18,a18,s18,h18⟩
  obtain ⟨v18,r18,a18,s18,h18⟩ := part18 (after17 img t d4) v17 a17 s17
  have run18 := run17.append r18
  have log18 := log17.append h18
  clear part18 run17 r18 log17 h18 a17 s17
  have part14 (a : StateSnap)
      (span14 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack14 : stackOK a.sp 31)
      (perm14 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14)) :
      RecordedContractN plan E P 1 (site img 14) (site img 15)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo14).setIfInBounds 20 hi14), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem14Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo14) (hi := hi14)
      ⟨1, 2, 20, 31, 19⟩ (l.code 14 (by decide)) (l.code 15 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack14 perm14
    have mem14 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo14).setIfInBounds 20 hi14), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 14 (by decide)) det (l.code 14 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide)) rfl
      rfl stack14 (by decide) span14 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14),perm14⟩ mem14Timed
    obtain ⟨v14,r14,a14,s14,h14⟩ := mem14 u cur snap
    exact ⟨v14,r14,a14,s14,h14⟩
  obtain ⟨v14,r14,a14,s14,h14⟩ := part14 (after18 img t d4) span14 stack14 perm14 v18 a18 s18
  have run14 := run18.append r14
  have log14 := log18.append h14
  clear part14 run18 r14 log18 h14 a18 s18
  have part15 (a : StateSnap)
      (span15 : SpanAt P a.sp 16 8)
      (stack15 : stackOK a.sp 31)
      (perm15 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo15 hi15)) :
      RecordedContractN plan E P 1 (site img 15) (site img 16)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo15).setIfInBounds 30 hi15), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem15Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo15) (hi := hi15)
      ⟨1, 4, 30, 31, 29⟩ (l.code 15 (by decide)) (l.code 16 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack15 rfl) perm15
    have mem15 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo15).setIfInBounds 30 hi15), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 15 (by decide)) det (l.code 15 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) rfl
      (BitVec.add_zero a.sp) stack15 (by decide) span15 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo15 hi15),perm15⟩ mem15Timed
    obtain ⟨v15,r15,a15,s15,h15⟩ := mem15 u cur snap
    exact ⟨v15,r15,a15,s15,h15⟩
  obtain ⟨v15,r15,a15,s15,h15⟩ := part15 (after14 img t d4 lo14 hi14) span15 stack15 perm15 v14 a14 s14
  have run15 := run14.append r15
  have log15 := log14.append h15
  clear part15 run14 r15 log14 h15 a14 s14
  exact ⟨v15,run15,a15,s15,log15⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 124, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g, (after1 img t).sp, (after1 img t).fl, patch (after1 img t).V ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g))).extractLsb' (8 * j) 8)⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after2 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 19⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t).g)).1, (after2 img t).sp, (after2 img t).fl, (after2 img t).V⟩

def after4 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (⟨(((after3 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), ((after3 img t)).sp, ((after3 img t)).fl, ((after3 img t)).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  { (after4 img t d4) with fl := none }

def after6 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after5 img t d4).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 20⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 20⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d4).g)).1, (after5 img t d4).sp, (after5 img t d4).fl, (after5 img t d4).V⟩

def after7 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  { (after6 img t d4) with fl := none }

def after10 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after7 img t d4).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after7 img t d4).g)).1, (after7 img t d4).sp, (after7 img t d4).fl, (after7 img t d4).V⟩

def out (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap := (after10 img t d4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 64)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) 16)
    (span2 : SpanAt P ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack2 : stackOK (after1 img t).sp 31)
    (perm2 : WriteNormalOK E s ((after1 img t).sp + BitVec.ofInt 64 (16)) 16)
    (span4 : SpanAt P ((baseOf ((after3 img t)).g ((after3 img t)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm4 : ReadOK s (after3 img t).V ((baseOf ((after3 img t)).g ((after3 img t)).sp 0 + BitVec.ofInt 64 (0))) 8 d4)
    (guard5 : cbzIsZero 1 0 (after4 img t d4).g = false) :
    RecordedContractN plan E P 9 (site img 0) (site img 11)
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
  have part5 (a : StateSnap)
      (guard5 : cbzIsZero 1 0 a.g = false) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v5,r5,a5,s5,h5⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 5 17 ⟨1, 12, 0⟩ false rfl edge5 cur snap guard5
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t d4) guard5 v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear part5 run4 r5 log4 h5 a4 s4
  have part6 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 20⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 20⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step6 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 0, 31, 20⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v6,_,r6,a6,s6⟩ := step6 u cur snap
    have h6 := Recorded.noData (P := P) r6 det cur (op := listing.op 6)
      (l.code 6 (by decide)) (l.planAt 6 (by decide))
      (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
    exact ⟨v6,r6,a6,(by dsimp only [atSnap]; exact s6),h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t d4) v5 a5 s5
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear part6 run5 r6 log5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 10)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq7 : Table.destination (Layout.pc (img.setting_valuePC) listing 7) 3 = Layout.pc (img.setting_valuePC) listing 10 :=
      jump_taken_eq (img.setting_valuePC) listing.entry 7 10 3 (by decide +kernel)
    obtain ⟨v7,r7,a7,s7,h7⟩ := Recorded.jump (P := P) good det 3
      (l.code 7 (by decide)) (l.code 10 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by rw [eq7]; have := good.low _ _ (l.code 10 (by decide)); omega)
      eq7 cur snap
    exact ⟨v7,r7,a7,s7,h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t d4) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part10 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step10 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 20, 0, 31, 1⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v10,_,r10,a10,s10⟩ := step10 u cur snap
    have h10 := Recorded.noData (P := P) r10 det cur (op := listing.op 10)
      (l.code 10 (by decide)) (l.planAt 10 (by decide))
      (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
    exact ⟨v10,r10,a10,(by dsimp only [atSnap]; exact s10),h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after7 img t d4) v7 a7 s7
  have run10 := run7.append r10
  have log10 := log7.append h10
  clear part10 run7 r10 log7 h10 a7 s7
  exact ⟨v10,run10,a10,s10,log10⟩

end path1

namespace path2
def after12 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after8 (img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap :=
  (⟨(((after12 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))).setIfInBounds 19 (((baseOf ((after12 img t)).g ((after12 img t)).sp 19 + BitVec.ofInt 64 (16)))), ((after12 img t)).sp, ((after12 img t)).fl, ((after12 img t)).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap :=
  { (after8 img t d8) with fl := none }

def after14 (img : Image) (t : StateSnap) (d8 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) : StateSnap :=
  ⟨(((after9 img t d8).g.setIfInBounds 19 lo14).setIfInBounds 20 hi14), (after9 img t d8).sp, (after9 img t d8).fl, (after9 img t d8).V⟩

def after15 (img : Image) (t : StateSnap) (d8 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) (lo15 : BitVec 64) (hi15 : BitVec 64) : StateSnap :=
  ⟨(((after14 img t d8 lo14 hi14).g.setIfInBounds 29 lo15).setIfInBounds 30 hi15), ((after14 img t d8 lo14 hi14).sp + BitVec.ofInt 64 (32)), (after14 img t d8 lo14 hi14).fl, (after14 img t d8 lo14 hi14).V⟩

def out (img : Image) (t : StateSnap) (d8 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) (lo15 : BitVec 64) (hi15 : BitVec 64) : StateSnap := (after15 img t d8 lo14 hi14 lo15 hi15)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) (lo15 : BitVec 64) (hi15 : BitVec 64)
    (guard12 : (!cbzIsZero 0 0 t.g) = true)
    (span8 : SpanAt P ((baseOf ((after12 img t)).g ((after12 img t)).sp 19 + BitVec.ofInt 64 (16))) 8 8)
    (perm8 : ReadOK s (after12 img t).V ((baseOf ((after12 img t)).g ((after12 img t)).sp 19 + BitVec.ofInt 64 (16))) 8 d8)
    (guard9 : cbzIsZero 1 0 (after8 img t d8).g = true)
    (span14 : SpanAt P ((after9 img t d8).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack14 : stackOK (after9 img t d8).sp 31)
    (perm14 : ReadOK s (after9 img t d8).V ((after9 img t d8).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14))
    (span15 : SpanAt P (after14 img t d8 lo14 hi14).sp 16 8)
    (stack15 : stackOK (after14 img t d8 lo14 hi14).sp 31)
    (perm15 : ReadOK s (after14 img t d8 lo14 hi14).V (after14 img t d8 lo14 hi14).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo15 hi15)) :
    RecordedContractN plan E P 5 (site img 12) (site img 16)
      (atSnap s t) (atSnap s (out img t d8 lo14 hi14 lo15 hi15)) := by
  intro u cur snap
  have part12 (a : StateSnap)
      (guard12 : (!cbzIsZero 0 0 a.g) = true) :
      RecordedContractN plan E P 1 (site img 12) (site img 8)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq12 : Table.destination (Layout.pc (img.setting_valuePC) listing 12) 524284#19 = Layout.pc (img.setting_valuePC) listing 8 :=
      bcond_taken_eq (img.setting_valuePC) listing.entry 12 8 524284 (by decide +kernel)
    have step12 := stepCbnzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) ⟨0, 524284, 0⟩
      (l.code 12 (by decide)) (l.code 8 (by decide))
      (word_continues 12 (by decide)) (word_noRaise 12 (by decide)) (by decide +kernel) rfl
      (by change (Table.destination (Layout.pc (img.setting_valuePC) listing 12) 524284#19).toNat < 2 ^ 55
          rw [eq12]
          have := good.low _ _ (l.code 8 (by decide))
          omega)
      (by dsimp only; rw [guard12]; exact eq12)
    obtain ⟨v12,_,r12,a12,s12⟩ := step12 u cur snap
    have h12 := Recorded.noData (P := P) r12 det cur (op := listing.op 12)
      (l.code 12 (by decide)) (l.planAt 12 (by decide))
      (word_continues 12 (by decide)).ne (word_noRaise 12 (by decide)) rfl
    exact ⟨v12,r12,a12,s12,h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 t guard12 u cur snap
  clear part12
  have part8 (a : StateSnap)
      (span8 : SpanAt P ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16))) 8 8)
      (perm8 : ReadOK s a.V ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16))) 8 d8) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))).setIfInBounds 19 (((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem8Timed := stepLdrPreTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16)))) ⟨1,16,19,0⟩ (d8)
      ((l).code 8 (by decide)) ((l).code 9 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm8) (beq_iff_eq.mpr (span8).aligned)
    have mem8 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))).setIfInBounds 19 (((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 19) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (16)) (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16))))
      ((l).planAt 8 (by decide)) (det) ((l).code 8 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span8) ⟨rfl,(d8),(perm8)⟩ mem8Timed
    obtain ⟨v8,r8,a8,s8,h8⟩ := mem8 u cur snap
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after12 img t) span8 perm8 v12 a12 s12
  have run8 := r12.append r8
  have log8 := h12.append h8
  clear part8 r12 r8 h12 h8 a12 s12
  have part9 (a : StateSnap)
      (guard9 : cbzIsZero 1 0 a.g = true) :
      RecordedContractN plan E P 1 (site img 9) (site img 14)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v9,r9,a9,s9,h9⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 9 14 ⟨1, 5, 0⟩ true rfl edge9 cur snap guard9
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t d8) guard9 v8 a8 s8
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear part9 run8 r9 log8 h9 a8 s8
  have part14 (a : StateSnap)
      (span14 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack14 : stackOK a.sp 31)
      (perm14 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14)) :
      RecordedContractN plan E P 1 (site img 14) (site img 15)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo14).setIfInBounds 20 hi14), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem14Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo14) (hi := hi14)
      ⟨1, 2, 20, 31, 19⟩ (l.code 14 (by decide)) (l.code 15 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack14 perm14
    have mem14 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo14).setIfInBounds 20 hi14), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 14 (by decide)) det (l.code 14 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide)) rfl
      rfl stack14 (by decide) span14 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14),perm14⟩ mem14Timed
    obtain ⟨v14,r14,a14,s14,h14⟩ := mem14 u cur snap
    exact ⟨v14,r14,a14,s14,h14⟩
  obtain ⟨v14,r14,a14,s14,h14⟩ := part14 (after9 img t d8) span14 stack14 perm14 v9 a9 s9
  have run14 := run9.append r14
  have log14 := log9.append h14
  clear part14 run9 r14 log9 h14 a9 s9
  have part15 (a : StateSnap)
      (span15 : SpanAt P a.sp 16 8)
      (stack15 : stackOK a.sp 31)
      (perm15 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo15 hi15)) :
      RecordedContractN plan E P 1 (site img 15) (site img 16)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo15).setIfInBounds 30 hi15), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem15Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo15) (hi := hi15)
      ⟨1, 4, 30, 31, 29⟩ (l.code 15 (by decide)) (l.code 16 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack15 rfl) perm15
    have mem15 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo15).setIfInBounds 30 hi15), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 15 (by decide)) det (l.code 15 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) rfl
      (BitVec.add_zero a.sp) stack15 (by decide) span15 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo15 hi15),perm15⟩ mem15Timed
    obtain ⟨v15,r15,a15,s15,h15⟩ := mem15 u cur snap
    exact ⟨v15,r15,a15,s15,h15⟩
  obtain ⟨v15,r15,a15,s15,h15⟩ := part15 (after14 img t d8 lo14 hi14) span15 stack15 perm15 v14 a14 s14
  have run15 := run14.append r15
  have log15 := log14.append h15
  clear part15 run14 r15 log14 h15 a14 s14
  exact ⟨v15,run15,a15,s15,log15⟩

end path2

namespace path3
def after12 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after8 (img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap :=
  (⟨(((after12 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))).setIfInBounds 19 (((baseOf ((after12 img t)).g ((after12 img t)).sp 19 + BitVec.ofInt 64 (16)))), ((after12 img t)).sp, ((after12 img t)).fl, ((after12 img t)).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap :=
  { (after8 img t d8) with fl := none }

def after10 (img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap :=
  ⟨(after9 img t d8).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after9 img t d8).g)).1, (after9 img t d8).sp, (after9 img t d8).fl, (after9 img t d8).V⟩

def out (img : Image) (t : StateSnap) (d8 : BitVec 64) : StateSnap := (after10 img t d8)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 64)
    (guard12 : (!cbzIsZero 0 0 t.g) = true)
    (span8 : SpanAt P ((baseOf ((after12 img t)).g ((after12 img t)).sp 19 + BitVec.ofInt 64 (16))) 8 8)
    (perm8 : ReadOK s (after12 img t).V ((baseOf ((after12 img t)).g ((after12 img t)).sp 19 + BitVec.ofInt 64 (16))) 8 d8)
    (guard9 : cbzIsZero 1 0 (after8 img t d8).g = false) :
    RecordedContractN plan E P 4 (site img 12) (site img 11)
      (atSnap s t) (atSnap s (out img t d8)) := by
  intro u cur snap
  have part12 (a : StateSnap)
      (guard12 : (!cbzIsZero 0 0 a.g) = true) :
      RecordedContractN plan E P 1 (site img 12) (site img 8)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq12 : Table.destination (Layout.pc (img.setting_valuePC) listing 12) 524284#19 = Layout.pc (img.setting_valuePC) listing 8 :=
      bcond_taken_eq (img.setting_valuePC) listing.entry 12 8 524284 (by decide +kernel)
    have step12 := stepCbnzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) ⟨0, 524284, 0⟩
      (l.code 12 (by decide)) (l.code 8 (by decide))
      (word_continues 12 (by decide)) (word_noRaise 12 (by decide)) (by decide +kernel) rfl
      (by change (Table.destination (Layout.pc (img.setting_valuePC) listing 12) 524284#19).toNat < 2 ^ 55
          rw [eq12]
          have := good.low _ _ (l.code 8 (by decide))
          omega)
      (by dsimp only; rw [guard12]; exact eq12)
    obtain ⟨v12,_,r12,a12,s12⟩ := step12 u cur snap
    have h12 := Recorded.noData (P := P) r12 det cur (op := listing.op 12)
      (l.code 12 (by decide)) (l.planAt 12 (by decide))
      (word_continues 12 (by decide)).ne (word_noRaise 12 (by decide)) rfl
    exact ⟨v12,r12,a12,s12,h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 t guard12 u cur snap
  clear part12
  have part8 (a : StateSnap)
      (span8 : SpanAt P ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16))) 8 8)
      (perm8 : ReadOK s a.V ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16))) 8 d8) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))).setIfInBounds 19 (((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem8Timed := stepLdrPreTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16)))) ⟨1,16,19,0⟩ (d8)
      ((l).code 8 (by decide)) ((l).code 9 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm8) (beq_iff_eq.mpr (span8).aligned)
    have mem8 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d8)))).setIfInBounds 19 (((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 19) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (16)) (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (16))))
      ((l).planAt 8 (by decide)) (det) ((l).code 8 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span8) ⟨rfl,(d8),(perm8)⟩ mem8Timed
    obtain ⟨v8,r8,a8,s8,h8⟩ := mem8 u cur snap
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after12 img t) span8 perm8 v12 a12 s12
  have run8 := r12.append r8
  have log8 := h12.append h8
  clear part8 r12 r8 h12 h8 a12 s12
  have part9 (a : StateSnap)
      (guard9 : cbzIsZero 1 0 a.g = false) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v9,r9,a9,s9,h9⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 9 14 ⟨1, 5, 0⟩ false rfl edge9 cur snap guard9
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t d8) guard9 v8 a8 s8
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear part9 run8 r9 log8 h9 a8 s8
  have part10 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step10 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 20, 0, 31, 1⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v10,_,r10,a10,s10⟩ := step10 u cur snap
    have h10 := Recorded.noData (P := P) r10 det cur (op := listing.op 10)
      (l.code 10 (by decide)) (l.planAt 10 (by decide))
      (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
    exact ⟨v10,r10,a10,(by dsimp only [atSnap]; exact s10),h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after9 img t d8) v9 a9 s9
  have run10 := run9.append r10
  have log10 := log9.append h10
  clear part10 run9 r10 log9 h10 a9 s9
  exact ⟨v10,run10,a10,s10,log10⟩

end path3

namespace path4
def after12 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after13 (img : Image) (t : StateSnap) (d13 : BitVec 64) : StateSnap :=
  (⟨(((after12 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d13)))), ((after12 img t)).sp, ((after12 img t)).fl, ((after12 img t)).V⟩ : StateSnap)

def after14 (img : Image) (t : StateSnap) (d13 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) : StateSnap :=
  ⟨(((after13 img t d13).g.setIfInBounds 19 lo14).setIfInBounds 20 hi14), (after13 img t d13).sp, (after13 img t d13).fl, (after13 img t d13).V⟩

def after15 (img : Image) (t : StateSnap) (d13 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) (lo15 : BitVec 64) (hi15 : BitVec 64) : StateSnap :=
  ⟨(((after14 img t d13 lo14 hi14).g.setIfInBounds 29 lo15).setIfInBounds 30 hi15), ((after14 img t d13 lo14 hi14).sp + BitVec.ofInt 64 (32)), (after14 img t d13 lo14 hi14).fl, (after14 img t d13 lo14 hi14).V⟩

def out (img : Image) (t : StateSnap) (d13 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) (lo15 : BitVec 64) (hi15 : BitVec 64) : StateSnap := (after15 img t d13 lo14 hi14 lo15 hi15)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d13 : BitVec 64) (lo14 : BitVec 64) (hi14 : BitVec 64) (lo15 : BitVec 64) (hi15 : BitVec 64)
    (guard12 : (!cbzIsZero 0 0 t.g) = false)
    (span13 : SpanAt P ((baseOf ((after12 img t)).g ((after12 img t)).sp 19 + BitVec.ofInt 64 (8))) 8 8)
    (perm13 : ReadOK s (after12 img t).V ((baseOf ((after12 img t)).g ((after12 img t)).sp 19 + BitVec.ofInt 64 (8))) 8 d13)
    (span14 : SpanAt P ((after13 img t d13).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack14 : stackOK (after13 img t d13).sp 31)
    (perm14 : ReadOK s (after13 img t d13).V ((after13 img t d13).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14))
    (span15 : SpanAt P (after14 img t d13 lo14 hi14).sp 16 8)
    (stack15 : stackOK (after14 img t d13 lo14 hi14).sp 31)
    (perm15 : ReadOK s (after14 img t d13 lo14 hi14).V (after14 img t d13 lo14 hi14).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo15 hi15)) :
    RecordedContractN plan E P 4 (site img 12) (site img 16)
      (atSnap s t) (atSnap s (out img t d13 lo14 hi14 lo15 hi15)) := by
  intro u cur snap
  have part12 (a : StateSnap)
      (guard12 : (!cbzIsZero 0 0 a.g) = false) :
      RecordedContractN plan E P 1 (site img 12) (site img 13)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq12 : Table.destination (Layout.pc (img.setting_valuePC) listing 12) 524284#19 = Layout.pc (img.setting_valuePC) listing 8 :=
      bcond_taken_eq (img.setting_valuePC) listing.entry 12 8 524284 (by decide +kernel)
    have step12 := stepCbnzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) ⟨0, 524284, 0⟩
      (l.code 12 (by decide)) (l.code 13 (by decide))
      (word_continues 12 (by decide)) (word_noRaise 12 (by decide)) (by decide +kernel) rfl
      (by change (Table.destination (Layout.pc (img.setting_valuePC) listing 12) 524284#19).toNat < 2 ^ 55
          rw [eq12]
          have := good.low _ _ (l.code 8 (by decide))
          omega)
      (by dsimp only; rw [guard12]; simp [Layout.pc, BitVec.add_assoc])
    obtain ⟨v12,_,r12,a12,s12⟩ := step12 u cur snap
    have h12 := Recorded.noData (P := P) r12 det cur (op := listing.op 12)
      (l.code 12 (by decide)) (l.planAt 12 (by decide))
      (word_continues 12 (by decide)).ne (word_noRaise 12 (by decide)) rfl
    exact ⟨v12,r12,a12,s12,h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 t guard12 u cur snap
  clear part12
  have part13 (a : StateSnap)
      (span13 : SpanAt P ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8))) 8 8)
      (perm13 : ReadOK s a.V ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8))) 8 d13) :
      RecordedContractN plan E P 1 (site img 13) (site img 14)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d13)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem13Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8)))) ⟨1,1,19,0⟩ (d13)
      ((l).code 13 (by decide)) ((l).code 14 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm13) (beq_iff_eq.mpr (span13).aligned)
    have mem13 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d13)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 19) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (a).g (a).sp 19 + BitVec.ofInt 64 (8))))
      ((l).planAt 13 (by decide)) (det) ((l).code 13 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span13) ⟨rfl,(d13),(perm13)⟩ mem13Timed
    obtain ⟨v13,r13,a13,s13,h13⟩ := mem13 u cur snap
    exact ⟨v13,r13,a13,s13,h13⟩
  obtain ⟨v13,r13,a13,s13,h13⟩ := part13 (after12 img t) span13 perm13 v12 a12 s12
  have run13 := r12.append r13
  have log13 := h12.append h13
  clear part13 r12 r13 h12 h13 a12 s12
  have part14 (a : StateSnap)
      (span14 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack14 : stackOK a.sp 31)
      (perm14 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14)) :
      RecordedContractN plan E P 1 (site img 14) (site img 15)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo14).setIfInBounds 20 hi14), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem14Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo14) (hi := hi14)
      ⟨1, 2, 20, 31, 19⟩ (l.code 14 (by decide)) (l.code 15 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack14 perm14
    have mem14 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo14).setIfInBounds 20 hi14), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 14 (by decide)) det (l.code 14 (by decide))
      (word_continues 14 (by decide)) (word_noRaise 14 (by decide)) rfl
      rfl stack14 (by decide) span14 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo14 hi14),perm14⟩ mem14Timed
    obtain ⟨v14,r14,a14,s14,h14⟩ := mem14 u cur snap
    exact ⟨v14,r14,a14,s14,h14⟩
  obtain ⟨v14,r14,a14,s14,h14⟩ := part14 (after13 img t d13) span14 stack14 perm14 v13 a13 s13
  have run14 := run13.append r14
  have log14 := log13.append h14
  clear part14 run13 r14 log13 h14 a13 s13
  have part15 (a : StateSnap)
      (span15 : SpanAt P a.sp 16 8)
      (stack15 : stackOK a.sp 31)
      (perm15 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo15 hi15)) :
      RecordedContractN plan E P 1 (site img 15) (site img 16)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo15).setIfInBounds 30 hi15), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem15Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo15) (hi := hi15)
      ⟨1, 4, 30, 31, 29⟩ (l.code 15 (by decide)) (l.code 16 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack15 rfl) perm15
    have mem15 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo15).setIfInBounds 30 hi15), (a.sp + BitVec.ofInt 64 (32)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 15 (by decide)) det (l.code 15 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) rfl
      (BitVec.add_zero a.sp) stack15 (by decide) span15 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo15 hi15),perm15⟩ mem15Timed
    obtain ⟨v15,r15,a15,s15,h15⟩ := mem15 u cur snap
    exact ⟨v15,r15,a15,s15,h15⟩
  obtain ⟨v15,r15,a15,s15,h15⟩ := part15 (after14 img t d13 lo14 hi14) span15 stack15 perm15 v14 a14 s14
  have run15 := run14.append r15
  have log15 := log14.append h15
  clear part15 run14 r15 log14 h15 a14 s14
  exact ⟨v15,run15,a15,s15,log15⟩

end path4

end CertiFFI.Card.Tests.SettingValue.Steps.setting_value
end
