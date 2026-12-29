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
public import CertiFFI.Card.Walk.OpStepBranch
public import CertiFFI.Card.Entry.CallSafety.SavePair

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.LeaveCall
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  halfPC : BitVec 64

def image : Image := ⟨0x100000c0⟩

namespace Steps.half

def ops : Nat → Listing.Op
  | 0 => .tbnz ⟨0, 0, 3, 0⟩
  | 1 => .ubfm ⟨1, 1, 1, 63, 0, 0⟩
  | 2 => .ret ⟨30⟩
  | 3 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 4 => .addImm ⟨1, 0, 0, 100, 0⟩
  | 5 => .addImm ⟨1, 29, 31, 0, 0⟩
  | _ => .bl 67108854

def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0x37000060, 0xd341fc00, 0xd65f03c0, 0xa9bf7bfd, 0x91019000, 0x910003fd, 0x97fffff6] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 3 then 16 else 1
abbrev site (img : Image) := Layout.pc img.halfPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.halfPC listing width

def accessPlan := Layout.plan (fun _ => image.halfPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.halfPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.half

end CertiFFI.Card.Tests.LeaveCall

namespace CertiFFI.Card.Tests.LeaveCall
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

end CertiFFI.Card.Tests.LeaveCall

namespace CertiFFI.Card.Tests.LeaveCall.Steps.half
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
  { t with fl := none }

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair (after0 img t) ⟨1, 126, 30, 31, 29⟩ ((after0 img t).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after4 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after3 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 100, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) (after3 img t).g (after3 img t).sp 0#4)).1, (after3 img t).sp, (after3 img t).fl, (after3 img t).V⟩

def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after4 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) (after4 img t).g (after4 img t).sp 0#4)).1, (after4 img t).sp, (after4 img t).fl, (after4 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after5 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : (!tbzIsZero 0 0 0 t.g) = true)
    (span3 : SpanAt P ((after0 img t).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack3 : stackOK (after0 img t).sp 31)
    (perm3 : WriteNormalOK E s ((after0 img t).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
    RecordedContractN plan E P 4 (site img 0) (site img 6)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (guard0 : (!tbzIsZero 0 0 0 a.g) = true) :
      RecordedContractN plan E P 1 (site img 0) (site img 3)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq0 : Table.destination (Layout.pc (img.halfPC) listing 0) 3#14 = Layout.pc (img.halfPC) listing 3 :=
      tbz_taken_eq (img.halfPC) listing.entry 0 3 3 (by decide +kernel)
    have step0 := stepTbnzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) ⟨0, 0, 3, 0⟩
      (l.code 0 (by decide)) (l.code 3 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by decide +kernel) rfl
      (by change (Table.destination (Layout.pc (img.halfPC) listing 0) 3#14).toNat < 2 ^ 55
          rw [eq0]
          have := good.low _ _ (l.code 3 (by decide))
          omega)
      (by dsimp only; rw [guard0]; exact eq0)
    obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
    have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
      (l.code 0 (by decide)) (l.planAt 0 (by decide))
      (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t guard0 u cur snap
  clear part0
  have part3 (a : StateSnap)
      (span3 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack3 : stackOK a.sp 31)
      (perm3 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem3Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 3 (by decide)) (l.code 4 (by decide))
      (word_continues 3 (by decide)) (word_noRaise 3 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack3 perm3.toWriteOK (beq_iff_eq.mpr span3.aligned)
    have mem3 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 3 (by decide)) det (l.code 3 (by decide))
      (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) rfl
      rfl stack3 (by decide) span3 perm3 mem3Timed
    obtain ⟨v3,r3,a3,s3,h3⟩ := mem3 u cur snap
    exact ⟨v3,r3,a3,s3,h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after0 img t) span3 stack3 perm3 v0 a0 s0
  have run3 := r0.append r3
  have log3 := h0.append h3
  clear part3 r0 r3 h0 h3 a0 s0
  have part4 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 100, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step4 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 100, 0⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v4,_,r4,a4,s4⟩ := step4 u cur snap
    have h4 := Recorded.noData (P := P) r4 det cur (op := listing.op 4)
      (l.code 4 (by decide)) (l.planAt 4 (by decide))
      (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
    exact ⟨v4,r4,a4,(by dsimp only [atSnap]; exact s4),h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after3 img t) v3 a3 s3
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear part4 run3 r4 log3 h4 a3 s3
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t) v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear part5 run4 r5 log4 h5 a4 s4
  exact ⟨v5,run5,a5,s5,log5⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.bitfieldG false true (⟨1, 1, 1, 63, 0, 0⟩) ((Bitfield.masks (⟨1, 1, 1, 63, 0, 0⟩)).get (by decide +kernel)).1 ((Bitfield.masks (⟨1, 1, 1, 63, 0, 0⟩)).get (by decide +kernel)).2 (after0 img t).g), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after1 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : (!tbzIsZero 0 0 0 t.g) = false) :
    RecordedContractN plan E P 2 (site img 0) (site img 2)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (guard0 : (!tbzIsZero 0 0 0 a.g) = false) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq0 : Table.destination (Layout.pc (img.halfPC) listing 0) 3#14 = Layout.pc (img.halfPC) listing 3 :=
      tbz_taken_eq (img.halfPC) listing.entry 0 3 3 (by decide +kernel)
    have step0 := stepTbnzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) ⟨0, 0, 3, 0⟩
      (l.code 0 (by decide)) (l.code 1 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by decide +kernel) rfl
      (by change (Table.destination (Layout.pc (img.halfPC) listing 0) 3#14).toNat < 2 ^ 55
          rw [eq0]
          have := good.low _ _ (l.code 3 (by decide))
          omega)
      (by dsimp only; rw [guard0]; simp [Layout.pc, BitVec.add_assoc])
    obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
    have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
      (l.code 0 (by decide)) (l.planAt 0 (by decide))
      (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t guard0 u cur snap
  clear part0
  have part1 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.bitfieldG false true (⟨1, 1, 1, 63, 0, 0⟩) ((Bitfield.masks (⟨1, 1, 1, 63, 0, 0⟩)).get (by decide +kernel)).1 ((Bitfield.masks (⟨1, 1, 1, 63, 0, 0⟩)).get (by decide +kernel)).2 a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step1 := stepUbfmTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 1, 1, 63, 0, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end path1

end CertiFFI.Card.Tests.LeaveCall.Steps.half
end
