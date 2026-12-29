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
namespace CertiFFI.Card.Tests.SameText
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  same_textPC : BitVec 64

def image : Image := ⟨0x400870⟩

namespace Steps.same_text

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .bl 8786
  | 3 => .subsImm ⟨0, 31, 0, 0, 0⟩
  | 4 => .csinc ⟨0, 31, 1, 31, 0⟩
  | 5 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x910003fd, 0x94002252, 0x7100001f, 0x1a9f17e0, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 5 then 8 else 1
abbrev site (img : Image) := Layout.pc img.same_textPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.same_textPC listing width

def accessPlan := Layout.plan (fun _ => image.same_textPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.same_textPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.same_text

end CertiFFI.Card.Tests.SameText

namespace CertiFFI.Card.Tests.SameText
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

end CertiFFI.Card.Tests.SameText

namespace CertiFFI.Card.Tests.SameText.Steps.same_text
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


abbrev checkedWords : List Nat := [0, 1, 3, 4, 5]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 126, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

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
  exact ⟨v1,run1,a1,s1,log1⟩

end path0

namespace path1
def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 0, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) t.g t.sp 0#4)).1, t.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 0, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) t.g t.sp 0#4)).2), t.V⟩

def after4 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after3 img t).g.setIfInBounds (Conditional.Csinc.operands (⟨0, 31, 1, 31, 0⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands (⟨0, 31, 1, 31, 0⟩)) (snapRegs (site img 4) (after3 img t).g (after3 img t).sp ((after3 img t).fl.getD 0#4))), (after3 img t).sp, some ((after3 img t).fl.getD 0#4), (after3 img t).V⟩

def after5 (img : Image) (t : StateSnap) (lo5 : BitVec 64) (hi5 : BitVec 64) : StateSnap :=
  ⟨(((after4 img t).g.setIfInBounds 29 lo5).setIfInBounds 30 hi5), ((after4 img t).sp + BitVec.ofInt 64 (16)), (after4 img t).fl, (after4 img t).V⟩

def out (img : Image) (t : StateSnap) (lo5 : BitVec 64) (hi5 : BitVec 64) : StateSnap := (after5 img t lo5 hi5)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo5 : BitVec 64) (hi5 : BitVec 64)
    (span5 : SpanAt P (after4 img t).sp 16 8)
    (stack5 : stackOK (after4 img t).sp 31)
    (perm5 : ReadOK s (after4 img t).V (after4 img t).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo5 hi5)) :
    RecordedContractN plan E P 3 (site img 3) (site img 6)
      (atSnap s t) (atSnap s (out img t lo5 hi5)) := by
  intro u cur snap
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 0, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) a.g a.sp 0#4)).1, a.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 0, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) a.g a.sp 0#4)).2), a.V⟩)) := by
    intro u cur snap
    have step3 := stepSubsImmTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 31, 0, 0, 0⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 t u cur snap
  clear part3
  have stored4 := (show (after3 img t).fl = some _ from rfl)
  have flags4 : (after3 img t).fl = some ((after3 img t).fl.getD 0#4) :=
    stored4.trans ((congrArg (fun o => some (Option.getD o 0#4)) stored4).trans (congrArg some Option.getD_some)).symm
  have part4 (a : StateSnap)
      (flags4 : a.fl = some (a.fl.getD 0#4)) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (Conditional.Csinc.operands (⟨0, 31, 1, 31, 0⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands (⟨0, 31, 1, 31, 0⟩)) (snapRegs (site img 4) a.g a.sp (a.fl.getD 0#4))), a.sp, some (a.fl.getD 0#4), a.V⟩)) := by
    intro u cur snap
    have ready4 : atState s a.g a.sp (some (a.fl.getD 0#4)) a.V u := by
      have before : atState s a.g a.sp a.fl a.V u := snap
      rw [flags4] at before
      exact before
    have step4 := stepCsincTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := (a.fl.getD 0#4)) (V := a.V) (⟨0, 31, 1, 31, 0⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v4,_,r4,a4,s4⟩ := step4 u cur ready4
    have h4 := Recorded.noData (P := P) r4 det cur (op := listing.op 4)
      (l.code 4 (by decide)) (l.planAt 4 (by decide))
      (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
    exact ⟨v4,r4,a4,(by dsimp only [atSnap]; exact s4),h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after3 img t) flags4 v3 a3 s3
  have run4 := r3.append r4
  have log4 := h3.append h4
  clear stored4 flags4 part4 r3 r4 h3 h4 a3 s3
  have part5 (a : StateSnap)
      (span5 : SpanAt P a.sp 16 8)
      (stack5 : stackOK a.sp 31)
      (perm5 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo5 hi5)) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo5).setIfInBounds 30 hi5), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem5Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo5) (hi := hi5)
      ⟨1, 2, 30, 31, 29⟩ (l.code 5 (by decide)) (l.code 6 (by decide))
      (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack5 rfl) perm5
    have mem5 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo5).setIfInBounds 30 hi5), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 5 (by decide)) det (l.code 5 (by decide))
      (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
      (BitVec.add_zero a.sp) stack5 (by decide) span5 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo5 hi5),perm5⟩ mem5Timed
    obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 u cur snap
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t) span5 stack5 perm5 v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear part5 run4 r5 log4 h5 a4 s4
  exact ⟨v5,run5,a5,s5,log5⟩

end path1

end CertiFFI.Card.Tests.SameText.Steps.same_text
end
