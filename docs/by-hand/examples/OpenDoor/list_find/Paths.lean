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

@[expose] public noncomputable section
namespace OpenDoor.list_find
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  list_findPC : BitVec 64

def image : Image := ⟨0x4008d4⟩

namespace Steps.list_find

def ops : Nat → Listing.Op
  | 0 => .cbnz ⟨1, 4, 0⟩
  | 1 => .jump 6
  | 2 => .ldrU ⟨1, 0, 0, 0⟩
  | 3 => .cbz ⟨1, 5, 0⟩
  | 4 => .ldrU ⟨1, 1, 0, 2⟩
  | 5 => .subsShift ⟨1, 0, 1, 0, 2, 31⟩
  | 6 => .condBranch ⟨524284, 1⟩
  | 7 => .ret ⟨30⟩
  | 8 => .movz ⟨1, 0, 0, 0⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 10
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xb5000080, 0x14000006, 0xf9400000, 0xb40000a0, 0xf9400402, 0xeb01005f, 0x54ffff81, 0xd65f03c0, 0xd2800000, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 2 then 8 else if i = 4 then 8 else 1
abbrev site (img : Image) := Layout.pc img.list_findPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.list_findPC listing width

def accessPlan := Layout.plan (fun _ => image.list_findPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.list_findPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.list_find

end OpenDoor.list_find

namespace OpenDoor.list_find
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

end OpenDoor.list_find

namespace OpenDoor.list_find.Steps.list_find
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


abbrev checkedWords : List Nat := [0, 1, 2, 4, 5, 8]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(3, 8, 5#19), (6, 2, 524284#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge3 : Loop.edgeOK listing 3 8 5#19 = true :=
  List.all_eq_true.mp edges_ok (3, 8, 5#19) (by decide)

theorem edge6 : Loop.edgeOK listing 6 2 524284#19 = true :=
  List.all_eq_true.mp edges_ok (6, 2, 524284#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after0 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : (!cbzIsZero 1 0 t.g) = true) :
    RecordedContractN plan E P 1 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have eq0 : Table.destination (Layout.pc (img.list_findPC) listing 0) 4#19 = Layout.pc (img.list_findPC) listing 4 :=
    bcond_taken_eq (img.list_findPC) listing.entry 0 4 4 (by decide +kernel)
  have step0 := stepCbnzTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) ⟨1, 4, 0⟩
    (l.code 0 (by decide)) (l.code 4 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.list_findPC) listing 0) 4#19).toNat < 2 ^ 55
        rw [eq0]
        have := good.low _ _ (l.code 4 (by decide))
        omega)
    (by dsimp only; rw [guard0]; exact eq0)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear eq0 step0
  exact ⟨v0,r0,a0,s0,h0⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  { (after0 img t) with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after1 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : (!cbzIsZero 1 0 t.g) = false) :
    RecordedContractN plan E P 2 (site img 0) (site img 7)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have eq0 : Table.destination (Layout.pc (img.list_findPC) listing 0) 4#19 = Layout.pc (img.list_findPC) listing 4 :=
    bcond_taken_eq (img.list_findPC) listing.entry 0 4 4 (by decide +kernel)
  have step0 := stepCbnzTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) ⟨1, 4, 0⟩
    (l.code 0 (by decide)) (l.code 1 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.list_findPC) listing 0) 4#19).toNat < 2 ^ 55
        rw [eq0]
        have := good.low _ _ (l.code 4 (by decide))
        omega)
    (by dsimp only; rw [guard0]; simp [Layout.pc, BitVec.add_assoc])
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear eq0 step0
  have eq1 : Table.destination (Layout.pc (img.list_findPC) listing 1) 6 = Layout.pc (img.list_findPC) listing 7 :=
    jump_taken_eq (img.list_findPC) listing.entry 1 7 6 (by decide +kernel)
  obtain ⟨v1,r1,a1,s1,h1⟩ := Recorded.jump (P := P) good det 6
    (l.code 1 (by decide)) (l.code 7 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [eq1]; have := good.low _ _ (l.code 7 (by decide)); omega)
    eq1 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear eq1 r0 r1 h0 h1 a0 s0
  exact ⟨v1,run1,a1,s1,log1⟩

end path1

namespace path2
def after4 (_img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after4 img t d4).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after4 img t d4).g)).1, (after4 img t d4).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after4 img t d4).g)).2), (after4 img t d4).V⟩

def after6 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (after5 img t d4)

def after2 (img : Image) (t : StateSnap) (d4 : BitVec 64) (d2 : BitVec 64) : StateSnap :=
  (⟨(((after6 img t d4)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d2)))), ((after6 img t d4)).sp, ((after6 img t d4)).fl, ((after6 img t d4)).V⟩ : StateSnap)

def after3 (img : Image) (t : StateSnap) (d4 : BitVec 64) (d2 : BitVec 64) : StateSnap :=
  { (after2 img t d4 d2) with fl := none }

def after8 (img : Image) (t : StateSnap) (d4 : BitVec 64) (d2 : BitVec 64) : StateSnap :=
  ⟨(after3 img t d4 d2).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after3 img t d4 d2).g), (after3 img t d4 d2).sp, (after3 img t d4 d2).fl, (after3 img t d4 d2).V⟩

def out (img : Image) (t : StateSnap) (d4 : BitVec 64) (d2 : BitVec 64) : StateSnap := (after8 img t d4 d2)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 64) (d2 : BitVec 64)
    (span4 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))) 8 8)
    (perm4 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))) 8 d4)
    (guard6 : ∃ fl, (after5 img t d4).fl = some fl ∧ condHolds 1 fl = true)
    (span2 : SpanAt P ((baseOf ((after6 img t d4)).g ((after6 img t d4)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm2 : ReadOK s (after6 img t d4).V ((baseOf ((after6 img t d4)).g ((after6 img t d4)).sp 0 + BitVec.ofInt 64 (0))) 8 d2)
    (guard3 : cbzIsZero 1 0 (after2 img t d4 d2).g = true) :
    RecordedContractN plan E P 6 (site img 4) (site img 9)
      (atSnap s t) (atSnap s (out img t d4 d2)) := by
  intro u cur snap
  have mem4Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8)))) ⟨1,1,0,2⟩ (d4)
    ((l).code 4 (by decide)) ((l).code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm4) (beq_iff_eq.mpr (span4).aligned)
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after4 img t d4)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))))
    ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
  clear mem4Timed mem4
  have step5 := stepSubsShiftTimed good det (s₀ := s) (g := (after4 img t d4).g)
    (sp := (after4 img t d4).sp) (fl := (after4 img t d4).fl) (V := (after4 img t d4).V) (⟨1, 0, 1, 0, 2, 31⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v4 a4 s4
  have h5 := Recorded.noData (P := P) r5 det a4 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear step5 r4 r5 h4 h5 a4 s4
  obtain ⟨v6,r6,a6,s6,h6⟩ := Loop.latch (P := P) (s := s) (t := (after5 img t d4))
    l good det 6 2 ⟨524284, 1⟩ true rfl edge6 a5 s5 guard6.choose_spec.1 guard6.choose_spec.2
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear run5 r6 log5 h6 a5 s5
  have mem2Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after6 img t d4)).g) (sp := ((after6 img t d4)).sp) (fl := ((after6 img t d4)).fl) (V := ((after6 img t d4)).V)
    (b := ((baseOf ((after6 img t d4)).g ((after6 img t d4)).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,0⟩ (d2)
    ((l).code 2 (by decide)) ((l).code 3 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm2) (beq_iff_eq.mpr (span2).aligned)
  have mem2 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after6 img t d4)) (z := (after2 img t d4 d2)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after6 img t d4)).g ((after6 img t d4)).sp 0 + BitVec.ofInt 64 (0))))
    ((l).planAt 2 (by decide)) (det) ((l).code 2 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span2) ⟨rfl,(d2),(perm2)⟩ mem2Timed
  obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 v6 a6 s6
  have run2 := run6.append r2
  have log2 := log6.append h2
  clear mem2Timed mem2 run6 r2 log6 h2 a6 s6
  obtain ⟨v3,r3,a3,s3,h3⟩ := Loop.guardStep (P := P) (s := s) (t := (after2 img t d4 d2))
    l good det 3 8 ⟨1, 5, 0⟩ true rfl edge3 a2 s2 guard3
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear run2 r3 log2 h3 a2 s2
  have step8 := stepMovzTimed good det (s₀ := s) (g := (after3 img t d4 d2).g)
    (sp := (after3 img t d4 d2).sp) (fl := (after3 img t d4 d2).fl) (V := (after3 img t d4 d2).V) (⟨1, 0, 0, 0⟩) (l.code 8 (by decide)) (l.code 9 (by decide)) (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v8,_,r8,a8,s8⟩ := step8 v3 a3 s3
  have h8 := Recorded.noData (P := P) r8 det a3 (op := listing.op 8)
    (l.code 8 (by decide)) (l.planAt 8 (by decide))
    (word_continues 8 (by decide)).ne (word_noRaise 8 (by decide)) rfl
  have run8 := run3.append r8
  have log8 := log3.append h8
  clear step8 run3 r8 log3 h8 a3 s3
  exact ⟨v8,run8,a8,s8,log8⟩

end path2

namespace path3
def after4 (_img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after4 img t d4).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after4 img t d4).g)).1, (after4 img t d4).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after4 img t d4).g)).2), (after4 img t d4).V⟩

def after6 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (after5 img t d4)

def after2 (img : Image) (t : StateSnap) (d4 : BitVec 64) (d2 : BitVec 64) : StateSnap :=
  (⟨(((after6 img t d4)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d2)))), ((after6 img t d4)).sp, ((after6 img t d4)).fl, ((after6 img t d4)).V⟩ : StateSnap)

def after3 (img : Image) (t : StateSnap) (d4 : BitVec 64) (d2 : BitVec 64) : StateSnap :=
  { (after2 img t d4 d2) with fl := none }

def out (img : Image) (t : StateSnap) (d4 : BitVec 64) (d2 : BitVec 64) : StateSnap := (after3 img t d4 d2)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 64) (d2 : BitVec 64)
    (span4 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))) 8 8)
    (perm4 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))) 8 d4)
    (guard6 : ∃ fl, (after5 img t d4).fl = some fl ∧ condHolds 1 fl = true)
    (span2 : SpanAt P ((baseOf ((after6 img t d4)).g ((after6 img t d4)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm2 : ReadOK s (after6 img t d4).V ((baseOf ((after6 img t d4)).g ((after6 img t d4)).sp 0 + BitVec.ofInt 64 (0))) 8 d2)
    (guard3 : cbzIsZero 1 0 (after2 img t d4 d2).g = false) :
    RecordedContractN plan E P 5 (site img 4) (site img 4)
      (atSnap s t) (atSnap s (out img t d4 d2)) := by
  intro u cur snap
  have mem4Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8)))) ⟨1,1,0,2⟩ (d4)
    ((l).code 4 (by decide)) ((l).code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm4) (beq_iff_eq.mpr (span4).aligned)
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after4 img t d4)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))))
    ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
  clear mem4Timed mem4
  have step5 := stepSubsShiftTimed good det (s₀ := s) (g := (after4 img t d4).g)
    (sp := (after4 img t d4).sp) (fl := (after4 img t d4).fl) (V := (after4 img t d4).V) (⟨1, 0, 1, 0, 2, 31⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v4 a4 s4
  have h5 := Recorded.noData (P := P) r5 det a4 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear step5 r4 r5 h4 h5 a4 s4
  obtain ⟨v6,r6,a6,s6,h6⟩ := Loop.latch (P := P) (s := s) (t := (after5 img t d4))
    l good det 6 2 ⟨524284, 1⟩ true rfl edge6 a5 s5 guard6.choose_spec.1 guard6.choose_spec.2
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear run5 r6 log5 h6 a5 s5
  have mem2Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after6 img t d4)).g) (sp := ((after6 img t d4)).sp) (fl := ((after6 img t d4)).fl) (V := ((after6 img t d4)).V)
    (b := ((baseOf ((after6 img t d4)).g ((after6 img t d4)).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,0⟩ (d2)
    ((l).code 2 (by decide)) ((l).code 3 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm2) (beq_iff_eq.mpr (span2).aligned)
  have mem2 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after6 img t d4)) (z := (after2 img t d4 d2)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after6 img t d4)).g ((after6 img t d4)).sp 0 + BitVec.ofInt 64 (0))))
    ((l).planAt 2 (by decide)) (det) ((l).code 2 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span2) ⟨rfl,(d2),(perm2)⟩ mem2Timed
  obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 v6 a6 s6
  have run2 := run6.append r2
  have log2 := log6.append h2
  clear mem2Timed mem2 run6 r2 log6 h2 a6 s6
  obtain ⟨v3,r3,a3,s3,h3⟩ := Loop.guardStep (P := P) (s := s) (t := (after2 img t d4 d2))
    l good det 3 8 ⟨1, 5, 0⟩ false rfl edge3 a2 s2 guard3
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end path3

namespace path4
def after4 (_img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  ⟨(after4 img t d4).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after4 img t d4).g)).1, (after4 img t d4).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 2, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after4 img t d4).g)).2), (after4 img t d4).V⟩

def after6 (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap :=
  (after5 img t d4)

def out (img : Image) (t : StateSnap) (d4 : BitVec 64) : StateSnap := (after6 img t d4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 64)
    (span4 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))) 8 8)
    (perm4 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))) 8 d4)
    (guard6 : ∃ fl, (after5 img t d4).fl = some fl ∧ condHolds 1 fl = false) :
    RecordedContractN plan E P 3 (site img 4) (site img 7)
      (atSnap s t) (atSnap s (out img t d4)) := by
  intro u cur snap
  have mem4Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8)))) ⟨1,1,0,2⟩ (d4)
    ((l).code 4 (by decide)) ((l).code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm4) (beq_iff_eq.mpr (span4).aligned)
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after4 img t d4)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))))
    ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
  clear mem4Timed mem4
  have step5 := stepSubsShiftTimed good det (s₀ := s) (g := (after4 img t d4).g)
    (sp := (after4 img t d4).sp) (fl := (after4 img t d4).fl) (V := (after4 img t d4).V) (⟨1, 0, 1, 0, 2, 31⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v4 a4 s4
  have h5 := Recorded.noData (P := P) r5 det a4 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear step5 r4 r5 h4 h5 a4 s4
  obtain ⟨v6,r6,a6,s6,h6⟩ := Loop.latch (P := P) (s := s) (t := (after5 img t d4))
    l good det 6 2 ⟨524284, 1⟩ false rfl edge6 a5 s5 guard6.choose_spec.1 guard6.choose_spec.2
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear run5 r6 log5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path4

end OpenDoor.list_find.Steps.list_find
end
