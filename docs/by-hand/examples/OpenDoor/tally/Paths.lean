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

@[expose] public noncomputable section
namespace OpenDoor.tally
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  tallyPC : BitVec 64

def image : Image := ⟨0x10000110⟩

namespace Steps.tally

def ops : Nat → Listing.Op
  | 0 => .orr ⟨1, 0, 0, 0, 31, 2⟩
  | 1 => .movz ⟨1, 0, 0, 0⟩
  | 2 => .subsShift ⟨1, 0, 1, 0, 2, 31⟩
  | 3 => .condBranch ⟨5, 2⟩
  | 4 => .ldrPost ⟨1, 8, 2, 3⟩
  | 5 => .addShift ⟨1, 0, 3, 0, 0, 0⟩
  | 6 => .subsShift ⟨1, 0, 2, 0, 1, 31⟩
  | 7 => .condBranch ⟨524285, 8⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 9
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xaa0003e2, 0xd2800000, 0xeb01005f, 0x540000a2, 0xf8408443, 0x8b030000, 0xeb02003f, 0x54ffffa8, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 4 then 8 else 1
abbrev site (img : Image) := Layout.pc img.tallyPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.tallyPC listing width

def accessPlan := Layout.plan (fun _ => image.tallyPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.tallyPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.tally

end OpenDoor.tally

namespace OpenDoor.tally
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

end OpenDoor.tally

namespace OpenDoor.tally.Steps.tally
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


abbrev checkedWords : List Nat := [0, 1, 2, 4, 5, 6]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(3, 8, 5#19), (7, 4, 524285#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge3 : Loop.edgeOK listing 3 8 5#19 = true :=
  List.all_eq_true.mp edges_ok (3, 8, 5#19) (by decide)

theorem edge7 : Loop.edgeOK listing 7 4 524285#19 = true :=
  List.all_eq_true.mp edges_ok (7, 4, 524285#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after0 img t).g), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)).1, (after1 img t).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)).2), (after1 img t).V⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  (after2 img t)

def out (img : Image) (t : StateSnap) : StateSnap := (after3 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard3 : ∃ fl, (after2 img t).fl = some fl ∧ condHolds 2 fl = true) :
    RecordedContractN plan E P 4 (site img 0) (site img 8)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepOrrTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 0, 31, 2⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  have step1 := stepMovzTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨1, 0, 0, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear step1 r0 r1 h0 h1 a0 s0
  have step2 := stepSubsShiftTimed good det (s₀ := s) (g := (after1 img t).g)
    (sp := (after1 img t).sp) (fl := (after1 img t).fl) (V := (after1 img t).V) (⟨1, 0, 1, 0, 2, 31⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear step2 run1 r2 log1 h2 a1 s1
  obtain ⟨v3,r3,a3,s3,h3⟩ := Loop.latch (P := P) (s := s) (t := (after2 img t))
    l good det 3 8 ⟨5, 2⟩ true rfl edge3 a2 s2 guard3.choose_spec.1 guard3.choose_spec.2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after0 img t).g), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)).1, (after1 img t).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)).2), (after1 img t).V⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  (after2 img t)

def out (img : Image) (t : StateSnap) : StateSnap := (after3 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard3 : ∃ fl, (after2 img t).fl = some fl ∧ condHolds 2 fl = false) :
    RecordedContractN plan E P 4 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepOrrTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 0, 31, 2⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  have step1 := stepMovzTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨1, 0, 0, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear step1 r0 r1 h0 h1 a0 s0
  have step2 := stepSubsShiftTimed good det (s₀ := s) (g := (after1 img t).g)
    (sp := (after1 img t).sp) (fl := (after1 img t).fl) (V := (after1 img t).V) (⟨1, 0, 1, 0, 2, 31⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear step2 run1 r2 log1 h2 a1 s1
  obtain ⟨v3,r3,a3,s3,h3⟩ := Loop.latch (P := P) (s := s) (t := (after2 img t))
    l good det 3 8 ⟨5, 2⟩ false rfl edge3 a2 s2 guard3.choose_spec.1 guard3.choose_spec.2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end path1

namespace path2
def after4 (_img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 3 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))).setIfInBounds 2 ((((baseOf (t).g (t).sp 2))) + BitVec.ofInt 64 (8)), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after4 img t d4).g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 3, 0, 0, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after4 img t d4).g)).1, (after4 img t d4).sp, (after4 img t d4).fl, (after4 img t d4).V⟩

def after6 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after5 img t d4).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 2, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d4).g)).1, (after5 img t d4).sp, some ((AddSubShift.result true true (⟨1, 0, 2, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d4).g)).2), (after5 img t d4).V⟩

def after7 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (after6 img t d4)

def out (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap := (after7 img t d4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 64)
    (span4 : SpanAt P ((baseOf (t).g (t).sp 2)) 8 8)
    (perm4 : ReadOK s t.V ((baseOf (t).g (t).sp 2)) 8 d4)
    (guard7 : ∃ fl, (after6 img t d4).fl = some fl ∧ condHolds 8 fl = true) :
    RecordedContractN plan E P 4 (site img 4) (site img 4)
      (atSnap s t) (atSnap s (out img t d4)) := by
  intro u cur snap
  have mem4Timed := stepLdrPostNormalTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 2))) ⟨1,8,2,3⟩ (d4)
    ((l).code 4 (by decide)) ((l).code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm4)
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after4 img t d4)) (rn := 2) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (t).g (t).sp 2)))
    ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    ((BitVec.add_zero _).trans (rfl : (baseOf (t).g (t).sp 2) = (((baseOf (t).g (t).sp 2))))) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
  clear mem4Timed mem4
  have step5 := stepAddShiftTimed good det (s₀ := s) (g := (after4 img t d4).g)
    (sp := (after4 img t d4).sp) (fl := (after4 img t d4).fl) (V := (after4 img t d4).V) (⟨1, 0, 3, 0, 0, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v4 a4 s4
  have h5 := Recorded.noData (P := P) r5 det a4 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear step5 r4 r5 h4 h5 a4 s4
  have step6 := stepSubsShiftTimed good det (s₀ := s) (g := (after5 img t d4).g)
    (sp := (after5 img t d4).sp) (fl := (after5 img t d4).fl) (V := (after5 img t d4).V) (⟨1, 0, 2, 0, 1, 31⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v6,_,r6,a6,s6⟩ := step6 v5 a5 s5
  have h6 := Recorded.noData (P := P) r6 det a5 (op := listing.op 6)
    (l.code 6 (by decide)) (l.planAt 6 (by decide))
    (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear step6 run5 r6 log5 h6 a5 s5
  obtain ⟨v7,r7,a7,s7,h7⟩ := Loop.latch (P := P) (s := s) (t := (after6 img t d4))
    l good det 7 4 ⟨524285, 8⟩ true rfl edge7 a6 s6 guard7.choose_spec.1 guard7.choose_spec.2
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path2

namespace path3
def after4 (_img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 3 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))).setIfInBounds 2 ((((baseOf (t).g (t).sp 2))) + BitVec.ofInt 64 (8)), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after4 img t d4).g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 3, 0, 0, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after4 img t d4).g)).1, (after4 img t d4).sp, (after4 img t d4).fl, (after4 img t d4).V⟩

def after6 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after5 img t d4).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 2, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d4).g)).1, (after5 img t d4).sp, some ((AddSubShift.result true true (⟨1, 0, 2, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d4).g)).2), (after5 img t d4).V⟩

def after7 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (after6 img t d4)

def out (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap := (after7 img t d4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 64)
    (span4 : SpanAt P ((baseOf (t).g (t).sp 2)) 8 8)
    (perm4 : ReadOK s t.V ((baseOf (t).g (t).sp 2)) 8 d4)
    (guard7 : ∃ fl, (after6 img t d4).fl = some fl ∧ condHolds 8 fl = false) :
    RecordedContractN plan E P 4 (site img 4) (site img 8)
      (atSnap s t) (atSnap s (out img t d4)) := by
  intro u cur snap
  have mem4Timed := stepLdrPostNormalTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 2))) ⟨1,8,2,3⟩ (d4)
    ((l).code 4 (by decide)) ((l).code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm4)
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after4 img t d4)) (rn := 2) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (t).g (t).sp 2)))
    ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    ((BitVec.add_zero _).trans (rfl : (baseOf (t).g (t).sp 2) = (((baseOf (t).g (t).sp 2))))) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
  clear mem4Timed mem4
  have step5 := stepAddShiftTimed good det (s₀ := s) (g := (after4 img t d4).g)
    (sp := (after4 img t d4).sp) (fl := (after4 img t d4).fl) (V := (after4 img t d4).V) (⟨1, 0, 3, 0, 0, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v4 a4 s4
  have h5 := Recorded.noData (P := P) r5 det a4 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear step5 r4 r5 h4 h5 a4 s4
  have step6 := stepSubsShiftTimed good det (s₀ := s) (g := (after5 img t d4).g)
    (sp := (after5 img t d4).sp) (fl := (after5 img t d4).fl) (V := (after5 img t d4).V) (⟨1, 0, 2, 0, 1, 31⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v6,_,r6,a6,s6⟩ := step6 v5 a5 s5
  have h6 := Recorded.noData (P := P) r6 det a5 (op := listing.op 6)
    (l.code 6 (by decide)) (l.planAt 6 (by decide))
    (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear step6 run5 r6 log5 h6 a5 s5
  obtain ⟨v7,r7,a7,s7,h7⟩ := Loop.latch (P := P) (s := s) (t := (after6 img t d4))
    l good det 7 4 ⟨524285, 8⟩ false rfl edge7 a6 s6 guard7.choose_spec.1 guard7.choose_spec.2
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path3

end OpenDoor.tally.Steps.tally
end
