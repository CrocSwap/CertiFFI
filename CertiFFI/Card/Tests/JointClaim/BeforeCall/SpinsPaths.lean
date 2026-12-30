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
namespace CertiFFI.Card.Tests.BeforeCall.SpinsCode
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  spinsPC : BitVec 64

def image : Image := ⟨0x100000bc⟩

namespace Steps.spins

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨1, 0, 31⟩
  | 1 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 2 => .movz ⟨1, 0, 16, 0⟩
  | 3 => .bl 67108858
  | 4 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 6
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xb400001f, 0xa9bf7bfd, 0xd2800200, 0x97fffffa, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 1 then 16 else if i = 4 then 8 else 1
abbrev site (img : Image) := Layout.pc img.spinsPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.spinsPC listing width

def accessPlan := Layout.plan (fun _ => image.spinsPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.spinsPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.spins

end CertiFFI.Card.Tests.BeforeCall.SpinsCode

namespace CertiFFI.Card.Tests.BeforeCall.SpinsCode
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

end CertiFFI.Card.Tests.BeforeCall.SpinsCode

namespace CertiFFI.Card.Tests.BeforeCall.SpinsCode.Steps.spins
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


abbrev checkedWords : List Nat := [1, 2, 4]

abbrev words_ok.words : List (BitVec 32) := [0xa9bf7bfd, 0xd2800200, 0xa8c17bfd]

theorem words_ok.all : (words_ok.words.all (fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i) = true) ∧
    ([(0, 0, 0#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true) := by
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

theorem edges_ok : [(0, 0, 0#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true :=
  words_ok.all.2

theorem edge0 : Loop.edgeOK listing 0 0 0#19 = true :=
  List.all_eq_true.mp edges_ok (0, 0, 0#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after0 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : cbzIsZero 1 31 t.g = true) :
    RecordedContractN plan E P 1 (site img 0) (site img 0)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (guard0 : cbzIsZero 1 31 a.g = true) :
      RecordedContractN plan E P 1 (site img 0) (site img 0)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 0 0 ⟨1, 0, 31⟩ true rfl edge0 cur snap guard0
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t guard0 u cur snap
  clear part0
  exact ⟨v0,r0,a0,s0,h0⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair (after0 img t) ⟨1, 126, 30, 31, 29⟩ ((after0 img t).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 16, 0⟩ : MoveWide.Fields) (after1 img t).g), (after1 img t).sp, (after1 img t).fl, (after1 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after2 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : cbzIsZero 1 31 t.g = false)
    (span1 : SpanAt P ((after0 img t).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack1 : stackOK (after0 img t).sp 31)
    (perm1 : WriteNormalOK E s ((after0 img t).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
    RecordedContractN plan E P 3 (site img 0) (site img 3)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (guard0 : cbzIsZero 1 31 a.g = false) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 0 0 ⟨1, 0, 31⟩ false rfl edge0 cur snap guard0
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t guard0 u cur snap
  clear part0
  have part1 (a : StateSnap)
      (span1 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack1 : stackOK a.sp 31)
      (perm1 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem1Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 1 (by decide)) (l.code 2 (by decide))
      (word_continues 1 (by decide)) (word_noRaise 1 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack1 perm1.toWriteOK (beq_iff_eq.mpr span1.aligned)
    have mem1 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 1 (by decide)) det (l.code 1 (by decide))
      (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) rfl
      rfl stack1 (by decide) span1 perm1 mem1Timed
    obtain ⟨v1,r1,a1,s1,h1⟩ := mem1 u cur snap
    exact ⟨v1,r1,a1,s1,h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t) span1 stack1 perm1 v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  have part2 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 2) (site img 3)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 16, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step2 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 16, 0⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end path1

namespace path2
def after4 (_img : Image) (t : StateSnap) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap :=
  ⟨((t.g.setIfInBounds 29 lo4).setIfInBounds 30 hi4), (t.sp + BitVec.ofInt 64 (16)), t.fl, t.V⟩

def out (img : Image) (t : StateSnap) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap := (after4 img t lo4 hi4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo4 : BitVec 64) (hi4 : BitVec 64)
    (span4 : SpanAt P t.sp 16 8)
    (stack4 : stackOK t.sp 31)
    (perm4 : ReadOK s t.V t.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo4 hi4)) :
    RecordedContractN plan E P 1 (site img 4) (site img 5)
      (atSnap s t) (atSnap s (out img t lo4 hi4)) := by
  intro u cur snap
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
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 t span4 stack4 perm4 u cur snap
  clear part4
  exact ⟨v4,r4,a4,s4,h4⟩

end path2

end CertiFFI.Card.Tests.BeforeCall.SpinsCode.Steps.spins
end
