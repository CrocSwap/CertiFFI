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
public import CertiFFI.Card.Walk.OpStepSigned
public import CertiFFI.Card.Entry.CallSafety.SavePair

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.LastPair
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  last_pairPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x770⟩

namespace Steps.last_pair

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .orr ⟨1, 0, 0, 0, 31, 1⟩
  | 2 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 3 => .bl 67108857
  | 4 => .subsImm ⟨1, 31, 0, 3, 0⟩
  | 5 => .condBranch ⟨5, 9⟩
  | 6 => .addShift ⟨1, 0, 0, 0, 1, 0⟩
  | 7 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | 8 => .ldurh ⟨510, 0, 0⟩
  | 9 => .ret ⟨30⟩
  | 10 => .movz ⟨1, 0, 0, 0⟩
  | 11 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 13
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0xaa0003e1, 0x910003fd, 0x97fffff9, 0xf1000c1f, 0x540000a9, 0x8b000020, 0xa8c17bfd, 0x785fe000, 0xd65f03c0, 0xd2800000, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 7 then 8 else if i = 11 then 8 else 1
abbrev site (img : Image) := Layout.pc img.last_pairPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.last_pairPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).last_pairPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x770) (by decide +kernel) page low h (by decide +kernel)

end Steps.last_pair

end CertiFFI.Card.Tests.LastPair

namespace CertiFFI.Card.Tests.LastPair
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

end CertiFFI.Card.Tests.LastPair

namespace CertiFFI.Card.Tests.LastPair.Steps.last_pair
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


abbrev checkedWords : List Nat := [0, 1, 2, 4, 6, 7, 8, 10, 11]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(5, 10, 5#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge5 : Loop.edgeOK listing 5 10 5#19 = true :=
  List.all_eq_true.mp edges_ok (5, 10, 5#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 126, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after0 img t).g)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 2) (after1 img t).g (after1 img t).sp 0#4)).1, (after1 img t).sp, (after1 img t).fl, (after1 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after2 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
    RecordedContractN plan E P 3 (site img 0) (site img 3)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (span0 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack0 : stackOK a.sp 31)
      (perm0 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem0Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 0 (by decide)) (l.code 1 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack0 perm0.toWriteOK (beq_iff_eq.mpr span0.aligned)
    have mem0 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 0 (by decide)) det (l.code 0 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
      rfl stack0 (by decide) span0 perm0 mem0Timed
    obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t span0 stack0 perm0 u cur snap
  clear part0
  have part1 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step1 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 1⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v1,_,r1,a1,s1⟩ := step1 u cur snap
    have h1 := Recorded.noData (P := P) r1 det cur (op := listing.op 1)
      (l.code 1 (by decide)) (l.planAt 1 (by decide))
      (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
    exact ⟨v1,r1,a1,(by dsimp only [atSnap]; exact s1),h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t) v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  have part2 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 2) (site img 3)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 2) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step2 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v2,_,r2,a2,s2⟩ := step2 u cur snap
    have h2 := Recorded.noData (P := P) r2 det cur (op := listing.op 2)
      (l.code 2 (by decide)) (l.planAt 2 (by decide))
      (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
    exact ⟨v2,r2,a2,(by dsimp only [atSnap]; exact s2),h2⟩
  obtain ⟨v2,r2,a2,s2,h2⟩ := part2 (after1 img t) v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear part2 run1 r2 log1 h2 a1 s1
  exact ⟨v2,run2,a2,s2,log2⟩

end path0

namespace path1
def after4 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 3, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) t.g t.sp 0#4)).1, t.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 3, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) t.g t.sp 0#4)).2), t.V⟩

def after5 (img : Image) (t : StateSnap) : StateSnap :=
  (after4 img t)

def after10 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after5 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after5 img t).g), (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after11 (img : Image) (t : StateSnap) (lo11 : BitVec 64) (hi11 : BitVec 64) : StateSnap :=
  ⟨(((after10 img t).g.setIfInBounds 29 lo11).setIfInBounds 30 hi11), ((after10 img t).sp + BitVec.ofInt 64 (16)), (after10 img t).fl, (after10 img t).V⟩

def out (img : Image) (t : StateSnap) (lo11 : BitVec 64) (hi11 : BitVec 64) : StateSnap := (after11 img t lo11 hi11)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo11 : BitVec 64) (hi11 : BitVec 64)
    (guard5 : ∃ fl, (after4 img t).fl = some fl ∧ condHolds 9 fl = true)
    (span11 : SpanAt P (after10 img t).sp 16 8)
    (stack11 : stackOK (after10 img t).sp 31)
    (perm11 : ReadOK s (after10 img t).V (after10 img t).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo11 hi11)) :
    RecordedContractN plan E P 4 (site img 4) (site img 12)
      (atSnap s t) (atSnap s (out img t lo11 hi11)) := by
  intro u cur snap
  have part4 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 3, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).1, a.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 3, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).2), a.V⟩)) := by
    intro u cur snap
    have step4 := stepSubsImmTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 31, 0, 3, 0⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v4,_,r4,a4,s4⟩ := step4 u cur snap
    have h4 := Recorded.noData (P := P) r4 det cur (op := listing.op 4)
      (l.code 4 (by decide)) (l.planAt 4 (by decide))
      (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
    exact ⟨v4,r4,a4,(by dsimp only [atSnap]; exact s4),h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 t u cur snap
  clear part4
  have part5 (a : StateSnap)
      (guard5 : ∃ fl, a.fl = some fl ∧ condHolds 9 fl = true) :
      RecordedContractN plan E P 1 (site img 5) (site img 10)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v5,r5,a5,s5,h5⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 5 10 ⟨5, 9⟩ true rfl edge5 cur snap guard5.choose_spec.1 guard5.choose_spec.2
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t) guard5 v4 a4 s4
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear part5 r4 r5 h4 h5 a4 s4
  have part10 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step10 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v10,_,r10,a10,s10⟩ := step10 u cur snap
    have h10 := Recorded.noData (P := P) r10 det cur (op := listing.op 10)
      (l.code 10 (by decide)) (l.planAt 10 (by decide))
      (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
    exact ⟨v10,r10,a10,(by dsimp only [atSnap]; exact s10),h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after5 img t) v5 a5 s5
  have run10 := run5.append r10
  have log10 := log5.append h10
  clear part10 run5 r10 log5 h10 a5 s5
  have part11 (a : StateSnap)
      (span11 : SpanAt P a.sp 16 8)
      (stack11 : stackOK a.sp 31)
      (perm11 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo11 hi11)) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo11).setIfInBounds 30 hi11), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem11Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo11) (hi := hi11)
      ⟨1, 2, 30, 31, 29⟩ (l.code 11 (by decide)) (l.code 12 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack11 rfl) perm11
    have mem11 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo11).setIfInBounds 30 hi11), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 11 (by decide)) det (l.code 11 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) rfl
      (BitVec.add_zero a.sp) stack11 (by decide) span11 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo11 hi11),perm11⟩ mem11Timed
    obtain ⟨v11,r11,a11,s11,h11⟩ := mem11 u cur snap
    exact ⟨v11,r11,a11,s11,h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 (after10 img t) span11 stack11 perm11 v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear part11 run10 r11 log10 h11 a10 s10
  exact ⟨v11,run11,a11,s11,log11⟩

end path1

namespace path2
def after4 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 3, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) t.g t.sp 0#4)).1, t.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 3, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) t.g t.sp 0#4)).2), t.V⟩

def after5 (img : Image) (t : StateSnap) : StateSnap :=
  (after4 img t)

def after6 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after5 img t).g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 0, 0, 1, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t).g)).1, (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) (lo7 : BitVec 64) (hi7 : BitVec 64) : StateSnap :=
  ⟨(((after6 img t).g.setIfInBounds 29 lo7).setIfInBounds 30 hi7), ((after6 img t).sp + BitVec.ofInt 64 (16)), (after6 img t).fl, (after6 img t).V⟩

def after8 (img : Image) (t : StateSnap) (lo7 : BitVec 64) (hi7 : BitVec 64) (d8 : BitVec 16) : StateSnap :=
  (⟨(((after7 img t lo7 hi7)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 16 32 false (Sail.BitVec.castWidth (d8)))), ((after7 img t lo7 hi7)).sp, ((after7 img t lo7 hi7)).fl, ((after7 img t lo7 hi7)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (lo7 : BitVec 64) (hi7 : BitVec 64) (d8 : BitVec 16) : StateSnap := (after8 img t lo7 hi7 d8)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo7 : BitVec 64) (hi7 : BitVec 64) (d8 : BitVec 16)
    (guard5 : ∃ fl, (after4 img t).fl = some fl ∧ condHolds 9 fl = false)
    (span7 : SpanAt P (after6 img t).sp 16 8)
    (stack7 : stackOK (after6 img t).sp 31)
    (perm7 : ReadOK s (after6 img t).V (after6 img t).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo7 hi7))
    (span8 : SpanAt P ((baseOf ((after7 img t lo7 hi7)).g ((after7 img t lo7 hi7)).sp 0 + BitVec.ofInt 64 (-2))) 2 1)
    (perm8 : ReadOK s (after7 img t lo7 hi7).V ((baseOf ((after7 img t lo7 hi7)).g ((after7 img t lo7 hi7)).sp 0 + BitVec.ofInt 64 (-2))) 2 d8) :
    RecordedContractN plan E P 5 (site img 4) (site img 9)
      (atSnap s t) (atSnap s (out img t lo7 hi7 d8)) := by
  intro u cur snap
  have part4 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 3, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).1, a.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 3, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).2), a.V⟩)) := by
    intro u cur snap
    have step4 := stepSubsImmTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 31, 0, 3, 0⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v4,_,r4,a4,s4⟩ := step4 u cur snap
    have h4 := Recorded.noData (P := P) r4 det cur (op := listing.op 4)
      (l.code 4 (by decide)) (l.planAt 4 (by decide))
      (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
    exact ⟨v4,r4,a4,(by dsimp only [atSnap]; exact s4),h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 t u cur snap
  clear part4
  have part5 (a : StateSnap)
      (guard5 : ∃ fl, a.fl = some fl ∧ condHolds 9 fl = false) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v5,r5,a5,s5,h5⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 5 10 ⟨5, 9⟩ false rfl edge5 cur snap guard5.choose_spec.1 guard5.choose_spec.2
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t) guard5 v4 a4 s4
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear part5 r4 r5 h4 h5 a4 s4
  have part6 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 0, 0, 1, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step6 := stepAddShiftTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 1, 0⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v6,_,r6,a6,s6⟩ := step6 u cur snap
    have h6 := Recorded.noData (P := P) r6 det cur (op := listing.op 6)
      (l.code 6 (by decide)) (l.planAt 6 (by decide))
      (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
    exact ⟨v6,r6,a6,(by dsimp only [atSnap]; exact s6),h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) v5 a5 s5
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear part6 run5 r6 log5 h6 a5 s5
  have part7 (a : StateSnap)
      (span7 : SpanAt P a.sp 16 8)
      (stack7 : stackOK a.sp 31)
      (perm7 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo7 hi7)) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo7).setIfInBounds 30 hi7), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem7Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo7) (hi := hi7)
      ⟨1, 2, 30, 31, 29⟩ (l.code 7 (by decide)) (l.code 8 (by decide))
      (word_continues 7 (by decide)) (word_noRaise 7 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack7 rfl) perm7
    have mem7 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo7).setIfInBounds 30 hi7), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 7 (by decide)) det (l.code 7 (by decide))
      (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) rfl
      (BitVec.add_zero a.sp) stack7 (by decide) span7 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo7 hi7),perm7⟩ mem7Timed
    obtain ⟨v7,r7,a7,s7,h7⟩ := mem7 u cur snap
    exact ⟨v7,r7,a7,s7,h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t) span7 stack7 perm7 v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap)
      (span8 : SpanAt P ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (-2))) 2 1)
      (perm8 : ReadOK s a.V ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (-2))) 2 d8) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 16 32 false (Sail.BitVec.castWidth (d8)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem8Timed := stepOffsetLoadNormalTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (-2)))) (OffsetRead.ldurh ⟨510,0,0⟩) (d8)
      ((l).code 8 (by decide)) ((l).code 9 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (by unfold Table.Width; decide) (perm8)
    have mem8 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 16 32 false (Sail.BitVec.castWidth (d8)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 0) (ix := none) (wr := false)
      (size := 2) (off := BitVec.ofInt 64 (-2)) (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (-2))))
      ((l).planAt 8 (by decide)) (det) ((l).code 8 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span8) ⟨rfl,(d8),(perm8)⟩ mem8Timed
    obtain ⟨v8,r8,a8,s8,h8⟩ := mem8 u cur snap
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t lo7 hi7) span8 perm8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  exact ⟨v8,run8,a8,s8,log8⟩

end path2

end CertiFFI.Card.Tests.LastPair.Steps.last_pair
end
