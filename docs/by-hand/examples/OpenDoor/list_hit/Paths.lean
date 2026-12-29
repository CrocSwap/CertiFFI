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
namespace OpenDoor.list_hit
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  list_hitPC : BitVec 64

def image : Image := ⟨0x400900⟩

namespace Steps.list_hit

def ops : Nat → Listing.Op
  | 0 => .orr ⟨1, 0, 0, 0, 31, 2⟩
  | 1 => .cbnz ⟨1, 4, 0⟩
  | 2 => .jump 11
  | 3 => .ldrU ⟨1, 0, 2, 2⟩
  | 4 => .cbz ⟨1, 9, 2⟩
  | 5 => .ldrU ⟨1, 1, 2, 0⟩
  | 6 => .subsShift ⟨1, 0, 1, 0, 0, 31⟩
  | 7 => .condBranch ⟨524284, 1⟩
  | 8 => .ldrU ⟨0, 4, 2, 1⟩
  | 9 => .movz ⟨0, 0, 1, 0⟩
  | 10 => .addShift ⟨0, 0, 0, 0, 1, 1⟩
  | 11 => .strU ⟨0, 4, 2, 1⟩
  | 12 => .ret ⟨30⟩
  | 13 => .movz ⟨0, 0, 0, 0⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 15
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xaa0003e2, 0xb5000080, 0x1400000b, 0xf9400042, 0xb4000122, 0xf9400440, 0xeb01001f, 0x54ffff81, 0xb9401041, 0x52800020, 0x0b000021, 0xb9001041, 0xd65f03c0, 0x52800000, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 3 then 8 else if i = 5 then 8 else if i = 8 then 4 else if i = 11 then 4 else 1
abbrev site (img : Image) := Layout.pc img.list_hitPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.list_hitPC listing width

def accessPlan := Layout.plan (fun _ => image.list_hitPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.list_hitPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.list_hit

end OpenDoor.list_hit

namespace OpenDoor.list_hit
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

end OpenDoor.list_hit

namespace OpenDoor.list_hit.Steps.list_hit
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 13]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(4, 13, 9#19), (7, 3, 524284#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge4 : Loop.edgeOK listing 4 13 9#19 = true :=
  List.all_eq_true.mp edges_ok (4, 13, 9#19) (by decide)

theorem edge7 : Loop.edgeOK listing 7 3 524284#19 = true :=
  List.all_eq_true.mp edges_ok (7, 3, 524284#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  { (after0 img t) with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after1 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard1 : (!cbzIsZero 1 0 (after0 img t).g) = true) :
    RecordedContractN plan E P 2 (site img 0) (site img 5)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepOrrTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 0, 31, 2⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  have eq1 : Table.destination (Layout.pc (img.list_hitPC) listing 1) 4#19 = Layout.pc (img.list_hitPC) listing 5 :=
    bcond_taken_eq (img.list_hitPC) listing.entry 1 5 4 (by decide +kernel)
  have step1 := stepCbnzTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) ⟨1, 4, 0⟩
    (l.code 1 (by decide)) (l.code 5 (by decide))
    (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.list_hitPC) listing 1) 4#19).toNat < 2 ^ 55
        rw [eq1]
        have := good.low _ _ (l.code 5 (by decide))
        omega)
    (by dsimp only; rw [guard1]; exact eq1)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear eq1 step1 r0 r1 h0 h1 a0 s0
  exact ⟨v1,run1,a1,s1,log1⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  { (after0 img t) with fl := none }

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  { (after1 img t) with fl := none }

def after13 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after2 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) (after2 img t).g), (after2 img t).sp, (after2 img t).fl, (after2 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after13 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard1 : (!cbzIsZero 1 0 (after0 img t).g) = false) :
    RecordedContractN plan E P 4 (site img 0) (site img 14)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepOrrTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 0, 31, 2⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  have eq1 : Table.destination (Layout.pc (img.list_hitPC) listing 1) 4#19 = Layout.pc (img.list_hitPC) listing 5 :=
    bcond_taken_eq (img.list_hitPC) listing.entry 1 5 4 (by decide +kernel)
  have step1 := stepCbnzTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) ⟨1, 4, 0⟩
    (l.code 1 (by decide)) (l.code 2 (by decide))
    (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.list_hitPC) listing 1) 4#19).toNat < 2 ^ 55
        rw [eq1]
        have := good.low _ _ (l.code 5 (by decide))
        omega)
    (by dsimp only; rw [guard1]; simp [Layout.pc, BitVec.add_assoc])
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear eq1 step1 r0 r1 h0 h1 a0 s0
  have eq2 : Table.destination (Layout.pc (img.list_hitPC) listing 2) 11 = Layout.pc (img.list_hitPC) listing 13 :=
    jump_taken_eq (img.list_hitPC) listing.entry 2 13 11 (by decide +kernel)
  obtain ⟨v2,r2,a2,s2,h2⟩ := Recorded.jump (P := P) good det 11
    (l.code 2 (by decide)) (l.code 13 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [eq2]; have := good.low _ _ (l.code 13 (by decide)); omega)
    eq2 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear eq2 run1 r2 log1 h2 a1 s1
  have step13 := stepMovzTimed good det (s₀ := s) (g := (after2 img t).g)
    (sp := (after2 img t).sp) (fl := (after2 img t).fl) (V := (after2 img t).V) (⟨0, 0, 0, 0⟩) (l.code 13 (by decide)) (l.code 14 (by decide)) (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v13,_,r13,a13,s13⟩ := step13 v2 a2 s2
  have h13 := Recorded.noData (P := P) r13 det a2 (op := listing.op 13)
    (l.code 13 (by decide)) (l.planAt 13 (by decide))
    (word_continues 13 (by decide)).ne (word_noRaise 13 (by decide)) rfl
  have run13 := run2.append r13
  have log13 := log2.append h13
  clear step13 run2 r13 log2 h13 a2 s2
  exact ⟨v13,run13,a13,s13,log13⟩

end path1

namespace path2
def after5 (_img : Image) (t : StateSnap) (d5 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d5)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after6 (img : Image) (t : StateSnap) (d5 : BitVec 64) : StateSnap :=
  ⟨(after5 img t d5).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 0, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d5).g)).1, (after5 img t d5).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 0, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d5).g)).2), (after5 img t d5).V⟩

def after7 (img : Image) (t : StateSnap) (d5 : BitVec 64) : StateSnap :=
  (after6 img t d5)

def after3 (img : Image) (t : StateSnap) (d5 : BitVec 64) (d3 : BitVec 64) : StateSnap :=
  (⟨(((after7 img t d5)).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d3)))), ((after7 img t d5)).sp, ((after7 img t d5)).fl, ((after7 img t d5)).V⟩ : StateSnap)

def after4 (img : Image) (t : StateSnap) (d5 : BitVec 64) (d3 : BitVec 64) : StateSnap :=
  { (after3 img t d5 d3) with fl := none }

def after13 (img : Image) (t : StateSnap) (d5 : BitVec 64) (d3 : BitVec 64) : StateSnap :=
  ⟨(after4 img t d5 d3).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) (after4 img t d5 d3).g), (after4 img t d5 d3).sp, (after4 img t d5 d3).fl, (after4 img t d5 d3).V⟩

def out (img : Image) (t : StateSnap) (d5 : BitVec 64) (d3 : BitVec 64) : StateSnap := (after13 img t d5 d3)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d5 : BitVec 64) (d3 : BitVec 64)
    (span5 : SpanAt P ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8))) 8 8)
    (perm5 : ReadOK s t.V ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8))) 8 d5)
    (guard7 : ∃ fl, (after6 img t d5).fl = some fl ∧ condHolds 1 fl = true)
    (span3 : SpanAt P ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (0))) 8 8)
    (perm3 : ReadOK s (after7 img t d5).V ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (0))) 8 d3)
    (guard4 : cbzIsZero 1 2 (after3 img t d5 d3).g = true) :
    RecordedContractN plan E P 6 (site img 5) (site img 14)
      (atSnap s t) (atSnap s (out img t d5 d3)) := by
  intro u cur snap
  have mem5Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8)))) ⟨1,1,2,0⟩ (d5)
    ((l).code 5 (by decide)) ((l).code 6 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm5) (beq_iff_eq.mpr (span5).aligned)
  have mem5 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after5 img t d5)) (rn := 2) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8))))
    ((l).planAt 5 (by decide)) (det) ((l).code 5 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span5) ⟨rfl,(d5),(perm5)⟩ mem5Timed
  obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 u cur snap
  clear mem5Timed mem5
  have step6 := stepSubsShiftTimed good det (s₀ := s) (g := (after5 img t d5).g)
    (sp := (after5 img t d5).sp) (fl := (after5 img t d5).fl) (V := (after5 img t d5).V) (⟨1, 0, 1, 0, 0, 31⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v6,_,r6,a6,s6⟩ := step6 v5 a5 s5
  have h6 := Recorded.noData (P := P) r6 det a5 (op := listing.op 6)
    (l.code 6 (by decide)) (l.planAt 6 (by decide))
    (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear step6 r5 r6 h5 h6 a5 s5
  obtain ⟨v7,r7,a7,s7,h7⟩ := Loop.latch (P := P) (s := s) (t := (after6 img t d5))
    l good det 7 3 ⟨524284, 1⟩ true rfl edge7 a6 s6 guard7.choose_spec.1 guard7.choose_spec.2
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear run6 r7 log6 h7 a6 s6
  have mem3Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after7 img t d5)).g) (sp := ((after7 img t d5)).sp) (fl := ((after7 img t d5)).fl) (V := ((after7 img t d5)).V)
    (b := ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (0)))) ⟨1,0,2,2⟩ (d3)
    ((l).code 3 (by decide)) ((l).code 4 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm3) (beq_iff_eq.mpr (span3).aligned)
  have mem3 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after7 img t d5)) (z := (after3 img t d5 d3)) (rn := 2) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (0))))
    ((l).planAt 3 (by decide)) (det) ((l).code 3 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span3) ⟨rfl,(d3),(perm3)⟩ mem3Timed
  obtain ⟨v3,r3,a3,s3,h3⟩ := mem3 v7 a7 s7
  have run3 := run7.append r3
  have log3 := log7.append h3
  clear mem3Timed mem3 run7 r3 log7 h3 a7 s7
  obtain ⟨v4,r4,a4,s4,h4⟩ := Loop.guardStep (P := P) (s := s) (t := (after3 img t d5 d3))
    l good det 4 13 ⟨1, 9, 2⟩ true rfl edge4 a3 s3 guard4
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear run3 r4 log3 h4 a3 s3
  have step13 := stepMovzTimed good det (s₀ := s) (g := (after4 img t d5 d3).g)
    (sp := (after4 img t d5 d3).sp) (fl := (after4 img t d5 d3).fl) (V := (after4 img t d5 d3).V) (⟨0, 0, 0, 0⟩) (l.code 13 (by decide)) (l.code 14 (by decide)) (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v13,_,r13,a13,s13⟩ := step13 v4 a4 s4
  have h13 := Recorded.noData (P := P) r13 det a4 (op := listing.op 13)
    (l.code 13 (by decide)) (l.planAt 13 (by decide))
    (word_continues 13 (by decide)).ne (word_noRaise 13 (by decide)) rfl
  have run13 := run4.append r13
  have log13 := log4.append h13
  clear step13 run4 r13 log4 h13 a4 s4
  exact ⟨v13,run13,a13,s13,log13⟩

end path2

namespace path3
def after5 (_img : Image) (t : StateSnap) (d5 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d5)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after6 (img : Image) (t : StateSnap) (d5 : BitVec 64) : StateSnap :=
  ⟨(after5 img t d5).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 0, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d5).g)).1, (after5 img t d5).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 0, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d5).g)).2), (after5 img t d5).V⟩

def after7 (img : Image) (t : StateSnap) (d5 : BitVec 64) : StateSnap :=
  (after6 img t d5)

def after3 (img : Image) (t : StateSnap) (d5 : BitVec 64) (d3 : BitVec 64) : StateSnap :=
  (⟨(((after7 img t d5)).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d3)))), ((after7 img t d5)).sp, ((after7 img t d5)).fl, ((after7 img t d5)).V⟩ : StateSnap)

def after4 (img : Image) (t : StateSnap) (d5 : BitVec 64) (d3 : BitVec 64) : StateSnap :=
  { (after3 img t d5 d3) with fl := none }

def out (img : Image) (t : StateSnap) (d5 : BitVec 64) (d3 : BitVec 64) : StateSnap := (after4 img t d5 d3)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d5 : BitVec 64) (d3 : BitVec 64)
    (span5 : SpanAt P ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8))) 8 8)
    (perm5 : ReadOK s t.V ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8))) 8 d5)
    (guard7 : ∃ fl, (after6 img t d5).fl = some fl ∧ condHolds 1 fl = true)
    (span3 : SpanAt P ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (0))) 8 8)
    (perm3 : ReadOK s (after7 img t d5).V ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (0))) 8 d3)
    (guard4 : cbzIsZero 1 2 (after3 img t d5 d3).g = false) :
    RecordedContractN plan E P 5 (site img 5) (site img 5)
      (atSnap s t) (atSnap s (out img t d5 d3)) := by
  intro u cur snap
  have mem5Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8)))) ⟨1,1,2,0⟩ (d5)
    ((l).code 5 (by decide)) ((l).code 6 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm5) (beq_iff_eq.mpr (span5).aligned)
  have mem5 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after5 img t d5)) (rn := 2) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8))))
    ((l).planAt 5 (by decide)) (det) ((l).code 5 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span5) ⟨rfl,(d5),(perm5)⟩ mem5Timed
  obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 u cur snap
  clear mem5Timed mem5
  have step6 := stepSubsShiftTimed good det (s₀ := s) (g := (after5 img t d5).g)
    (sp := (after5 img t d5).sp) (fl := (after5 img t d5).fl) (V := (after5 img t d5).V) (⟨1, 0, 1, 0, 0, 31⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v6,_,r6,a6,s6⟩ := step6 v5 a5 s5
  have h6 := Recorded.noData (P := P) r6 det a5 (op := listing.op 6)
    (l.code 6 (by decide)) (l.planAt 6 (by decide))
    (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear step6 r5 r6 h5 h6 a5 s5
  obtain ⟨v7,r7,a7,s7,h7⟩ := Loop.latch (P := P) (s := s) (t := (after6 img t d5))
    l good det 7 3 ⟨524284, 1⟩ true rfl edge7 a6 s6 guard7.choose_spec.1 guard7.choose_spec.2
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear run6 r7 log6 h7 a6 s6
  have mem3Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after7 img t d5)).g) (sp := ((after7 img t d5)).sp) (fl := ((after7 img t d5)).fl) (V := ((after7 img t d5)).V)
    (b := ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (0)))) ⟨1,0,2,2⟩ (d3)
    ((l).code 3 (by decide)) ((l).code 4 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm3) (beq_iff_eq.mpr (span3).aligned)
  have mem3 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after7 img t d5)) (z := (after3 img t d5 d3)) (rn := 2) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (0))))
    ((l).planAt 3 (by decide)) (det) ((l).code 3 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span3) ⟨rfl,(d3),(perm3)⟩ mem3Timed
  obtain ⟨v3,r3,a3,s3,h3⟩ := mem3 v7 a7 s7
  have run3 := run7.append r3
  have log3 := log7.append h3
  clear mem3Timed mem3 run7 r3 log7 h3 a7 s7
  obtain ⟨v4,r4,a4,s4,h4⟩ := Loop.guardStep (P := P) (s := s) (t := (after3 img t d5 d3))
    l good det 4 13 ⟨1, 9, 2⟩ false rfl edge4 a3 s3 guard4
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear run3 r4 log3 h4 a3 s3
  exact ⟨v4,run4,a4,s4,log4⟩

end path3

namespace path4
def after5 (_img : Image) (t : StateSnap) (d5 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d5)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after6 (img : Image) (t : StateSnap) (d5 : BitVec 64) : StateSnap :=
  ⟨(after5 img t d5).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 0, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d5).g)).1, (after5 img t d5).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 0, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d5).g)).2), (after5 img t d5).V⟩

def after7 (img : Image) (t : StateSnap) (d5 : BitVec 64) : StateSnap :=
  (after6 img t d5)

def after8 (img : Image) (t : StateSnap) (d5 : BitVec 64) (d8 : BitVec 32) : StateSnap :=
  (⟨(((after7 img t d5)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d8)))), ((after7 img t d5)).sp, ((after7 img t d5)).fl, ((after7 img t d5)).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d5 : BitVec 64) (d8 : BitVec 32) : StateSnap :=
  ⟨(after8 img t d5 d8).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) (after8 img t d5 d8).g), (after8 img t d5 d8).sp, (after8 img t d5 d8).fl, (after8 img t d5 d8).V⟩

def after10 (img : Image) (t : StateSnap) (d5 : BitVec 64) (d8 : BitVec 32) : StateSnap :=
  ⟨(after9 img t d5 d8).g.setIfInBounds 1 (AddSubShift.result false false (⟨0, 0, 0, 0, 1, 1⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after9 img t d5 d8).g)).1, (after9 img t d5 d8).sp, (after9 img t d5 d8).fl, (after9 img t d5 d8).V⟩

def after11 (img : Image) (t : StateSnap) (d5 : BitVec 64) (d8 : BitVec 32) : StateSnap :=
  (⟨((after10 img t d5 d8)).g, ((after10 img t d5 d8)).sp, ((after10 img t d5 d8)).fl, patch ((after10 img t d5 d8)).V (((baseOf ((after10 img t d5 d8)).g ((after10 img t d5 d8)).sp 2 + BitVec.ofInt 64 (16)))) 4 (fun j => (Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 1 (IsaWitness.Release.Export.KitL1.onGpr ((after10 img t d5 d8)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d5 : BitVec 64) (d8 : BitVec 32) : StateSnap := (after11 img t d5 d8)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d5 : BitVec 64) (d8 : BitVec 32)
    (span5 : SpanAt P ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8))) 8 8)
    (perm5 : ReadOK s t.V ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8))) 8 d5)
    (guard7 : ∃ fl, (after6 img t d5).fl = some fl ∧ condHolds 1 fl = false)
    (span8 : SpanAt P ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (16))) 4 4)
    (perm8 : ReadOK s (after7 img t d5).V ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (16))) 4 d8)
    (span11 : SpanAt P ((baseOf ((after10 img t d5 d8)).g ((after10 img t d5 d8)).sp 2 + BitVec.ofInt 64 (16))) 4 4)
    (perm11 : WriteNormalOK E s ((baseOf ((after10 img t d5 d8)).g ((after10 img t d5 d8)).sp 2 + BitVec.ofInt 64 (16))) 4) :
    RecordedContractN plan E P 7 (site img 5) (site img 12)
      (atSnap s t) (atSnap s (out img t d5 d8)) := by
  intro u cur snap
  have mem5Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8)))) ⟨1,1,2,0⟩ (d5)
    ((l).code 5 (by decide)) ((l).code 6 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm5) (beq_iff_eq.mpr (span5).aligned)
  have mem5 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after5 img t d5)) (rn := 2) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (t).g (t).sp 2 + BitVec.ofInt 64 (8))))
    ((l).planAt 5 (by decide)) (det) ((l).code 5 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span5) ⟨rfl,(d5),(perm5)⟩ mem5Timed
  obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 u cur snap
  clear mem5Timed mem5
  have step6 := stepSubsShiftTimed good det (s₀ := s) (g := (after5 img t d5).g)
    (sp := (after5 img t d5).sp) (fl := (after5 img t d5).fl) (V := (after5 img t d5).V) (⟨1, 0, 1, 0, 0, 31⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v6,_,r6,a6,s6⟩ := step6 v5 a5 s5
  have h6 := Recorded.noData (P := P) r6 det a5 (op := listing.op 6)
    (l.code 6 (by decide)) (l.planAt 6 (by decide))
    (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear step6 r5 r6 h5 h6 a5 s5
  obtain ⟨v7,r7,a7,s7,h7⟩ := Loop.latch (P := P) (s := s) (t := (after6 img t d5))
    l good det 7 3 ⟨524284, 1⟩ false rfl edge7 a6 s6 guard7.choose_spec.1 guard7.choose_spec.2
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear run6 r7 log6 h7 a6 s6
  have mem8Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after7 img t d5)).g) (sp := ((after7 img t d5)).sp) (fl := ((after7 img t d5)).fl) (V := ((after7 img t d5)).V)
    (b := ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (16)))) ⟨0,4,2,1⟩ (d8)
    ((l).code 8 (by decide)) ((l).code 9 (by decide))
    (word_continues 8 (by decide)) (word_noRaise 8 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm8) (beq_iff_eq.mpr (span8).aligned)
  have mem8 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after7 img t d5)) (z := (after8 img t d5 d8)) (rn := 2) (ix := none) (wr := false)
    (size := 4) (off := BitVec.ofInt 64 (16)) (b := ((baseOf ((after7 img t d5)).g ((after7 img t d5)).sp 2 + BitVec.ofInt 64 (16))))
    ((l).planAt 8 (by decide)) (det) ((l).code 8 (by decide))
    (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span8) ⟨rfl,(d8),(perm8)⟩ mem8Timed
  obtain ⟨v8,r8,a8,s8,h8⟩ := mem8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear mem8Timed mem8 run7 r8 log7 h8 a7 s7
  have step9 := stepMovzTimed good det (s₀ := s) (g := (after8 img t d5 d8).g)
    (sp := (after8 img t d5 d8).sp) (fl := (after8 img t d5 d8).fl) (V := (after8 img t d5 d8).V) (⟨0, 0, 1, 0⟩) (l.code 9 (by decide)) (l.code 10 (by decide)) (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v9,_,r9,a9,s9⟩ := step9 v8 a8 s8
  have h9 := Recorded.noData (P := P) r9 det a8 (op := listing.op 9)
    (l.code 9 (by decide)) (l.planAt 9 (by decide))
    (word_continues 9 (by decide)).ne (word_noRaise 9 (by decide)) rfl
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear step9 run8 r9 log8 h9 a8 s8
  have step10 := stepAddShiftTimed good det (s₀ := s) (g := (after9 img t d5 d8).g)
    (sp := (after9 img t d5 d8).sp) (fl := (after9 img t d5 d8).fl) (V := (after9 img t d5 d8).V) (⟨0, 0, 0, 0, 1, 1⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v10,_,r10,a10,s10⟩ := step10 v9 a9 s9
  have h10 := Recorded.noData (P := P) r10 det a9 (op := listing.op 10)
    (l.code 10 (by decide)) (l.planAt 10 (by decide))
    (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
  have run10 := run9.append r10
  have log10 := log9.append h10
  clear step10 run9 r10 log9 h10 a9 s9
  have mem11Timed := stepStrUTimed (good) (det) (s₀ := s)
    (g := ((after10 img t d5 d8)).g) (sp := ((after10 img t d5 d8)).sp) (fl := ((after10 img t d5 d8)).fl) (V := ((after10 img t d5 d8)).V)
    (b := ((baseOf ((after10 img t d5 d8)).g ((after10 img t d5 d8)).sp 2 + BitVec.ofInt 64 (16)))) ⟨0,4,2,1⟩
    ((l).code 11 (by decide)) ((l).code 12 (by decide))
    (word_continues 11 (by decide)) (word_noRaise 11 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm11).toWriteOK (beq_iff_eq.mpr (span11).aligned)
  have mem11 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after10 img t d5 d8)) (z := (after11 img t d5 d8)) (rn := 2) (ix := none) (wr := true)
    (size := 4) (off := BitVec.ofInt 64 (16)) (b := ((baseOf ((after10 img t d5 d8)).g ((after10 img t d5 d8)).sp 2 + BitVec.ofInt 64 (16))))
    ((l).planAt 11 (by decide)) (det) ((l).code 11 (by decide))
    (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span11) (perm11) mem11Timed
  obtain ⟨v11,r11,a11,s11,h11⟩ := mem11 v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear mem11Timed mem11 run10 r11 log10 h11 a10 s10
  exact ⟨v11,run11,a11,s11,log11⟩

end path4

end OpenDoor.list_hit.Steps.list_hit
end
