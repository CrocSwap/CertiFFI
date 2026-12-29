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
namespace CertiFFI.Card.Tests.LessBytes
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  less_bytesPC : BitVec 64

def image : Image := ⟨0x4008b0⟩

namespace Steps.less_bytes

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .bl 8434
  | 3 => .ubfm ⟨0, 0, 31, 31, 0, 0⟩
  | 4 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 6
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x910003fd, 0x940020f2, 0x531f7c00, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 4 then 8 else 1
abbrev site (img : Image) := Layout.pc img.less_bytesPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.less_bytesPC listing width

def accessPlan := Layout.plan (fun _ => image.less_bytesPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.less_bytesPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.less_bytes

end CertiFFI.Card.Tests.LessBytes

namespace CertiFFI.Card.Tests.LessBytes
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

end CertiFFI.Card.Tests.LessBytes

namespace CertiFFI.Card.Tests.LessBytes.Steps.less_bytes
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


abbrev checkedWords : List Nat := [0, 1, 3, 4]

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
def after3 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.bitfieldG false true (⟨0, 0, 31, 31, 0, 0⟩) ((Bitfield.masks (⟨0, 0, 31, 31, 0, 0⟩)).get (by decide +kernel)).1 ((Bitfield.masks (⟨0, 0, 31, 31, 0, 0⟩)).get (by decide +kernel)).2 t.g), t.sp, t.fl, t.V⟩

def after4 (img : Image) (t : StateSnap) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap :=
  ⟨(((after3 img t).g.setIfInBounds 29 lo4).setIfInBounds 30 hi4), ((after3 img t).sp + BitVec.ofInt 64 (16)), (after3 img t).fl, (after3 img t).V⟩

def out (img : Image) (t : StateSnap) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap := (after4 img t lo4 hi4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo4 : BitVec 64) (hi4 : BitVec 64)
    (span4 : SpanAt P (after3 img t).sp 16 8)
    (stack4 : stackOK (after3 img t).sp 31)
    (perm4 : ReadOK s (after3 img t).V (after3 img t).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo4 hi4)) :
    RecordedContractN plan E P 2 (site img 3) (site img 5)
      (atSnap s t) (atSnap s (out img t lo4 hi4)) := by
  intro u cur snap
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.bitfieldG false true (⟨0, 0, 31, 31, 0, 0⟩) ((Bitfield.masks (⟨0, 0, 31, 31, 0, 0⟩)).get (by decide +kernel)).1 ((Bitfield.masks (⟨0, 0, 31, 31, 0, 0⟩)).get (by decide +kernel)).2 a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step3 := stepUbfmTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 31, 31, 0, 0⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 t u cur snap
  clear part3
  have part4 (a : StateSnap)
      (span4 : SpanAt P a.sp 16 8)
      (stack4 : stackOK a.sp 31)
      (perm4 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo4 hi4)) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo4).setIfInBounds 30 hi4), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem4Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo4) (hi := hi4)
      ⟨1, 2, 30, 31, 29⟩ (l.code 4 (by decide)) (l.code 5 (by decide))
      (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack4 rfl) perm4
    have mem4 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo4).setIfInBounds 30 hi4), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 4 (by decide)) det (l.code 4 (by decide))
      (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
      (BitVec.add_zero a.sp) stack4 (by decide) span4 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo4 hi4),perm4⟩ mem4Timed
    obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
    exact ⟨v4,r4,a4,s4,h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after3 img t) span4 stack4 perm4 v3 a3 s3
  have run4 := r3.append r4
  have log4 := h3.append h4
  clear part4 r3 r4 h3 h4 a3 s3
  exact ⟨v4,run4,a4,s4,log4⟩

end path1

end CertiFFI.Card.Tests.LessBytes.Steps.less_bytes
end
