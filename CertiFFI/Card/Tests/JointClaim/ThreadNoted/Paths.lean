/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ThreadSteps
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
namespace CertiFFI.Card.Tests.ThreadNoted
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  notedPC : BitVec 64

def image : Image := ⟨0x400150⟩

namespace Steps.noted

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .bl 26
  | 3 => .mrs ⟨1, 3, 13, 0, 2, 1⟩
  | 4 => .addImm ⟨1, 1, 1, 0, 1⟩
  | 5 => .addImm ⟨1, 1, 1, 16, 0⟩
  | 6 => .ldrU ⟨0, 0, 1, 0⟩
  | 7 => .addImm ⟨0, 0, 0, 1, 0⟩
  | 8 => .strU ⟨0, 0, 1, 0⟩
  | 9 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 11
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x910003fd, 0x9400001a, 0xd53bd041, 0x91400021, 0x91004021, 0xb9400020, 0x11000400, 0xb9000020, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 6 then 4 else if i = 8 then 4 else if i = 9 then 8 else 1
abbrev site (img : Image) := Layout.pc img.notedPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.notedPC listing width

def accessPlan := Layout.plan (fun _ => image.notedPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.notedPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.noted

end CertiFFI.Card.Tests.ThreadNoted

namespace CertiFFI.Card.Tests.ThreadNoted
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

end CertiFFI.Card.Tests.ThreadNoted

namespace CertiFFI.Card.Tests.ThreadNoted.Steps.noted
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


abbrev checkedWords : List Nat := [0, 1, 4, 5, 6, 7, 8, 9]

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
def after4 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 1, 1, 0, 1⟩ : AddSubImm.Fields) (snapRegs (site img 4) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩

def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after4 img t).g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 1, 1, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) (after4 img t).g (after4 img t).sp 0#4)).1, (after4 img t).sp, (after4 img t).fl, (after4 img t).V⟩

def after6 (img : Image) (t : StateSnap) (d6 : BitVec 32) : StateSnap :=
  (⟨(((after5 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d6)))), ((after5 img t)).sp, ((after5 img t)).fl, ((after5 img t)).V⟩ : StateSnap)

def after7 (img : Image) (t : StateSnap) (d6 : BitVec 32) : StateSnap :=
  ⟨(after6 img t d6).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨0, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 7) (after6 img t d6).g (after6 img t d6).sp 0#4)).1, (after6 img t d6).sp, (after6 img t d6).fl, (after6 img t d6).V⟩

def after8 (img : Image) (t : StateSnap) (d6 : BitVec 32) : StateSnap :=
  (⟨((after7 img t d6)).g, ((after7 img t d6)).sp, ((after7 img t d6)).fl, patch ((after7 img t d6)).V (((baseOf ((after7 img t d6)).g ((after7 img t d6)).sp 1 + BitVec.ofInt 64 (0)))) 4 (fun j => (Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 0 (IsaWitness.Release.Export.KitL1.onGpr ((after7 img t d6)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d6 : BitVec 32) (lo9 : BitVec 64) (hi9 : BitVec 64) : StateSnap :=
  ⟨(((after8 img t d6).g.setIfInBounds 29 lo9).setIfInBounds 30 hi9), ((after8 img t d6).sp + BitVec.ofInt 64 (16)), (after8 img t d6).fl, (after8 img t d6).V⟩

def out (img : Image) (t : StateSnap) (d6 : BitVec 32) (lo9 : BitVec 64) (hi9 : BitVec 64) : StateSnap := (after9 img t d6 lo9 hi9)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d6 : BitVec 32) (lo9 : BitVec 64) (hi9 : BitVec 64)
    (span6 : SpanAt P ((baseOf ((after5 img t)).g ((after5 img t)).sp 1 + BitVec.ofInt 64 (0))) 4 4)
    (perm6 : ReadOK s (after5 img t).V ((baseOf ((after5 img t)).g ((after5 img t)).sp 1 + BitVec.ofInt 64 (0))) 4 d6)
    (span8 : SpanAt P ((baseOf ((after7 img t d6)).g ((after7 img t d6)).sp 1 + BitVec.ofInt 64 (0))) 4 4)
    (perm8 : WriteNormalOK E s ((baseOf ((after7 img t d6)).g ((after7 img t d6)).sp 1 + BitVec.ofInt 64 (0))) 4)
    (span9 : SpanAt P (after8 img t d6).sp 16 8)
    (stack9 : stackOK (after8 img t d6).sp 31)
    (perm9 : ReadOK s (after8 img t d6).V (after8 img t d6).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo9 hi9)) :
    RecordedContractN plan E P 6 (site img 4) (site img 10)
      (atSnap s t) (atSnap s (out img t d6 lo9 hi9)) := by
  intro u cur snap
  have part4 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 1, 1, 0, 1⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step4 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 1, 1, 0, 1⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v4,_,r4,a4,s4⟩ := step4 u cur snap
    have h4 := Recorded.noData (P := P) r4 det cur (op := listing.op 4)
      (l.code 4 (by decide)) (l.planAt 4 (by decide))
      (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
    exact ⟨v4,r4,a4,(by dsimp only [atSnap]; exact s4),h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 t u cur snap
  clear part4
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 1, 1, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 1, 1, 16, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t) v4 a4 s4
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear part5 r4 r5 h4 h5 a4 s4
  have part6 (a : StateSnap)
      (span6 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))) 4 4)
      (perm6 : ReadOK s a.V ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))) 4 d6) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d6)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem6Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0)))) ⟨0,0,1,0⟩ (d6)
      ((l).code 6 (by decide)) ((l).code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm6) (beq_iff_eq.mpr (span6).aligned)
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d6)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 1) (ix := none) (wr := false)
      (size := 4) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))))
      ((l).planAt 6 (by decide)) (det) ((l).code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span6) ⟨rfl,(d6),(perm6)⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) span6 perm6 v5 a5 s5
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear part6 run5 r6 log5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨0, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 7) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step7 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 0, 1, 0⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t d6) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap)
      (span8 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))) 4 4)
      (perm8 : WriteNormalOK E s ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))) 4) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0)))) 4 (fun j => (Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 0 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem8Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0)))) ⟨0,0,1,0⟩
      ((l).code 8 (by decide)) ((l).code 9 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm8).toWriteOK (beq_iff_eq.mpr (span8).aligned)
    have mem8 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0)))) 4 (fun j => (Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 0 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 1) (ix := none) (wr := true)
      (size := 4) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))))
      ((l).planAt 8 (by decide)) (det) ((l).code 8 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span8) (perm8) mem8Timed
    obtain ⟨v8,r8,a8,s8,h8⟩ := mem8 u cur snap
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t d6) span8 perm8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  have part9 (a : StateSnap)
      (span9 : SpanAt P a.sp 16 8)
      (stack9 : stackOK a.sp 31)
      (perm9 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo9 hi9)) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo9).setIfInBounds 30 hi9), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem9Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo9) (hi := hi9)
      ⟨1, 2, 30, 31, 29⟩ (l.code 9 (by decide)) (l.code 10 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack9 rfl) perm9
    have mem9 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo9).setIfInBounds 30 hi9), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 9 (by decide)) det (l.code 9 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) rfl
      (BitVec.add_zero a.sp) stack9 (by decide) span9 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo9 hi9),perm9⟩ mem9Timed
    obtain ⟨v9,r9,a9,s9,h9⟩ := mem9 u cur snap
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t d6) span9 stack9 perm9 v8 a8 s8
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear part9 run8 r9 log8 h9 a8 s8
  exact ⟨v9,run9,a9,s9,log9⟩

end path1

namespace single3
/-- `mrs x1, tpidr_el0`. Only for the joint claim with a variable of the thread. `free`: programs may read the register, `Header.threadReadable` of the statement.
Use it with `RestThread.read`. Behind it, x1 holds the address in the thread register (TPIDR_EL0), and a variable of the thread stands a fixed distance after this address. -/
theorem step {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (t : StateSnap)
    (free : CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FgtTpidrOff (IsaWitness.Std.Cycle.seeReset s).regs) :
    Claim.Joint.ThreadContract plan E (site img 3) (site img 4)
      (fun u => atSnap s t u ∧ Claim.Joint.ThreadSame s u)
      (fun v => atSnap s ⟨t.g.setIfInBounds 1 (ArmFull.Register.TPIDR_EL0.get s.regs), t.sp, t.fl, t.V⟩ v ∧ Claim.Joint.ThreadSame s v) :=
  Claim.Joint.stepThread 1 (Claim.Joint.threadSite good det (l.planAt 3 (by decide)) (l.code 3 (by decide)) ⟨_, l.code 4 (by decide)⟩ (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel)) (by decide) free

end single3

end CertiFFI.Card.Tests.ThreadNoted.Steps.noted
end
