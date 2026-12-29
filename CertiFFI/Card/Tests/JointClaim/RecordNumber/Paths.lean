/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdSteps
public import CertiFFI.Card.Entry.CallSafety.SimdMoves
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
namespace CertiFFI.Card.Tests.RecordNumber
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  record_numberPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x7b0⟩

namespace Steps.record_number

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .orr ⟨1, 0, 0, 0, 31, 1⟩
  | 2 => .plain 0x2f00e400#32
  | 3 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 4 => .bl 67108856
  | 5 => .subsImm ⟨1, 31, 0, 2, 0⟩
  | 6 => .condBranch ⟨4, 9⟩
  | 7 => .addImm ⟨1, 0, 1, 2, 0⟩
  | 8 => .movz ⟨1, 0, 0, 1⟩
  | 9 => .bl 67108747
  | 10 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 12
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0xaa0003e1, 0x2f00e400, 0x910003fd, 0x97fffff8, 0xf100081f, 0x54000089, 0x91000820, 0xd2800001, 0x97ffff8b, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 10 then 8 else 1
abbrev site (img : Image) := Layout.pc img.record_numberPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.record_numberPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).record_numberPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x7b0) (by decide +kernel) page low h (by decide +kernel)

end Steps.record_number

end CertiFFI.Card.Tests.RecordNumber

namespace CertiFFI.Card.Tests.RecordNumber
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

end CertiFFI.Card.Tests.RecordNumber

namespace CertiFFI.Card.Tests.RecordNumber.Steps.record_number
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


abbrev checkedWords : List Nat := [0, 1, 3, 5, 7, 8, 10]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(6, 10, 4#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge6 : Loop.edgeOK listing 6 10 4#19 = true :=
  List.all_eq_true.mp edges_ok (6, 10, 4#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 126, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after0 img t).g)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after1 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
    RecordedContractN plan E P 2 (site img 0) (site img 2)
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
  exact ⟨v1,run1,a1,s1,log1⟩

end path0

namespace path1
def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after3 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN plan E P 1 (site img 3) (site img 4)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step3 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 t u cur snap
  clear part3
  exact ⟨v3,r3,a3,s3,h3⟩

end path1

namespace path2
def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) t.g t.sp 0#4)).1, t.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) t.g t.sp 0#4)).2), t.V⟩

def after6 (img : Image) (t : StateSnap) : StateSnap :=
  (after5 img t)

def out (img : Image) (t : StateSnap) : StateSnap := (after6 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard6 : ∃ fl, (after5 img t).fl = some fl ∧ condHolds 9 fl = true) :
    RecordedContractN plan E P 2 (site img 5) (site img 10)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) a.g a.sp 0#4)).1, a.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) a.g a.sp 0#4)).2), a.V⟩)) := by
    intro u cur snap
    have step5 := stepSubsImmTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 31, 0, 2, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap)
      (guard6 : ∃ fl, a.fl = some fl ∧ condHolds 9 fl = true) :
      RecordedContractN plan E P 1 (site img 6) (site img 10)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v6,r6,a6,s6,h6⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 6 10 ⟨4, 9⟩ true rfl edge6 cur snap guard6.choose_spec.1 guard6.choose_spec.2
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) guard6 v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path2

namespace path3
def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) t.g t.sp 0#4)).1, t.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) t.g t.sp 0#4)).2), t.V⟩

def after6 (img : Image) (t : StateSnap) : StateSnap :=
  (after5 img t)

def after7 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after6 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 1, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 7) (after6 img t).g (after6 img t).sp 0#4)).1, (after6 img t).sp, (after6 img t).fl, (after6 img t).V⟩

def after8 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after7 img t).g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 1⟩ : MoveWide.Fields) (after7 img t).g), (after7 img t).sp, (after7 img t).fl, (after7 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after8 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard6 : ∃ fl, (after5 img t).fl = some fl ∧ condHolds 9 fl = false) :
    RecordedContractN plan E P 4 (site img 5) (site img 9)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) a.g a.sp 0#4)).1, a.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) a.g a.sp 0#4)).2), a.V⟩)) := by
    intro u cur snap
    have step5 := stepSubsImmTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 31, 0, 2, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap)
      (guard6 : ∃ fl, a.fl = some fl ∧ condHolds 9 fl = false) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v6,r6,a6,s6,h6⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 6 10 ⟨4, 9⟩ false rfl edge6 cur snap guard6.choose_spec.1 guard6.choose_spec.2
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) guard6 v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 1, 2, 0⟩ : AddSubImm.Fields) (snapRegs (site img 7) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step7 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 2, 0⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 1⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step8 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 1⟩) (l.code 8 (by decide)) (l.code 9 (by decide)) (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v8,_,r8,a8,s8⟩ := step8 u cur snap
    have h8 := Recorded.noData (P := P) r8 det cur (op := listing.op 8)
      (l.code 8 (by decide)) (l.planAt 8 (by decide))
      (word_continues 8 (by decide)).ne (word_noRaise 8 (by decide)) rfl
    exact ⟨v8,r8,a8,(by dsimp only [atSnap]; exact s8),h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t) v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  exact ⟨v8,run8,a8,s8,log8⟩

end path3

namespace path4
def after10 (_img : Image) (t : StateSnap) (lo10 : BitVec 64) (hi10 : BitVec 64) : StateSnap :=
  ⟨((t.g.setIfInBounds 29 lo10).setIfInBounds 30 hi10), (t.sp + BitVec.ofInt 64 (16)), t.fl, t.V⟩

def out (img : Image) (t : StateSnap) (lo10 : BitVec 64) (hi10 : BitVec 64) : StateSnap := (after10 img t lo10 hi10)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo10 : BitVec 64) (hi10 : BitVec 64)
    (span10 : SpanAt P t.sp 16 8)
    (stack10 : stackOK t.sp 31)
    (perm10 : ReadOK s t.V t.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo10 hi10)) :
    RecordedContractN plan E P 1 (site img 10) (site img 11)
      (atSnap s t) (atSnap s (out img t lo10 hi10)) := by
  intro u cur snap
  have part10 (a : StateSnap)
      (span10 : SpanAt P a.sp 16 8)
      (stack10 : stackOK a.sp 31)
      (perm10 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo10 hi10)) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo10).setIfInBounds 30 hi10), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem10Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo10) (hi := hi10)
      ⟨1, 2, 30, 31, 29⟩ (l.code 10 (by decide)) (l.code 11 (by decide))
      (word_continues 10 (by decide)) (word_noRaise 10 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack10 rfl) perm10
    have mem10 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo10).setIfInBounds 30 hi10), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 10 (by decide)) det (l.code 10 (by decide))
      (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) rfl
      (BitVec.add_zero a.sp) stack10 (by decide) span10 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo10 hi10),perm10⟩ mem10Timed
    obtain ⟨v10,r10,a10,s10,h10⟩ := mem10 u cur snap
    exact ⟨v10,r10,a10,s10,h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 t span10 stack10 perm10 u cur snap
  clear part10
  exact ⟨v10,r10,a10,s10,h10⟩

end path4

/-- No instruction here can switch vector instructions off. For `SimdRecord.Contract.lift`, which carries a `pathK.body` over
to states with vector registers. -/
theorem keeps : ((List.range listing.count).all fun i => SimdRecord.keepsVectors (listing.op i)) = true := by
  decide +kernel

namespace vector2
theorem step {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (x : Simd.Snap) :
    SimdRecord.Contract plan E P 1 (site img 2) (site img 3)
      (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x 0 (0x0#128))) :=
  SimdRecord.movi ⟨0, 1, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0⟩ (by decide +kernel) ⟨good, det, l.planAt 2 (by decide), l.code 2 (by decide), ⟨_, l.code 3 (by decide)⟩,
    by simp [Layout.pc, BitVec.add_assoc], by decide +kernel⟩ x (by decide +kernel) (by decide +kernel) rfl _ (by decide +kernel)

end vector2

end CertiFFI.Card.Tests.RecordNumber.Steps.record_number
end
