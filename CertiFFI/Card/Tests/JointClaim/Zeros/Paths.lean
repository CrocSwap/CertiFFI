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
namespace CertiFFI.Card.Tests.Zeros
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  zerosPC : BitVec 64

def image : Image := ⟨0x100007f0⟩

namespace Steps.zeros

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨1, 23, 1⟩
  | 1 => .orr ⟨1, 0, 0, 0, 31, 3⟩
  | 2 => .movz ⟨1, 0, 0, 0⟩
  | 3 => .addShift ⟨1, 0, 1, 4, 3, 5⟩
  | 4 => .jump 4
  | 5 => .addImm ⟨1, 3, 3, 16, 0⟩
  | 6 => .subsShift ⟨1, 0, 5, 0, 3, 31⟩
  | 7 => .condBranch ⟨15, 0⟩
  | 8 => .ldrU ⟨0, 3, 3, 1⟩
  | 9 => .cbnz ⟨0, 524284, 1⟩
  | 10 => .ldrU ⟨0, 2, 3, 4⟩
  | 11 => .cbz ⟨0, 524282, 4⟩
  | 12 => .ldrU ⟨1, 0, 3, 1⟩
  | 13 => .addExtend ⟨1, 4, 2, 0, 1, 4⟩
  | 14 => .ldrbPost ⟨1, 1, 2⟩
  | 15 => .subsImm ⟨0, 31, 2, 0, 0⟩
  | 16 => .csinc ⟨1, 0, 1, 0, 0⟩
  | 17 => .subsShift ⟨1, 0, 1, 0, 4, 31⟩
  | 18 => .condBranch ⟨524284, 1⟩
  | 19 => .addImm ⟨1, 3, 3, 16, 0⟩
  | 20 => .subsShift ⟨1, 0, 5, 0, 3, 31⟩
  | 21 => .condBranch ⟨524275, 1⟩
  | 22 => .ret ⟨30⟩
  | 23 => .movz ⟨1, 0, 0, 0⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 25
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xb40002e1, 0xaa0003e3, 0xd2800000, 0x8b011065, 0x14000004, 0x91004063, 0xeb05007f, 0x540001e0, 0xb9400c61, 0x35ffff81, 0xb9400864, 0x34ffff44, 0xf9400061, 0x8b244024, 0x38401422, 0x7100005f, 0x9a801400, 0xeb01009f, 0x54ffff81, 0x91004063, 0xeb05007f, 0x54fffe61, 0xd65f03c0, 0xd2800000, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 8 then 4 else if i = 10 then 4 else if i = 12 then 8 else 1
abbrev site (img : Image) := Layout.pc img.zerosPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.zerosPC listing width

def accessPlan := Layout.plan (fun _ => image.zerosPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.zerosPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.zeros

end CertiFFI.Card.Tests.Zeros

namespace CertiFFI.Card.Tests.Zeros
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

end CertiFFI.Card.Tests.Zeros

namespace CertiFFI.Card.Tests.Zeros.Steps.zeros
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


abbrev checkedWords : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 23]

abbrev words_ok.words : List (BitVec 32) := [0xaa0003e3, 0xd2800000, 0x8b011065, 0x14000004, 0x91004063, 0xeb05007f, 0xb9400c61, 0x35ffff81, 0xb9400864, 0xf9400061, 0x8b244024, 0x38401422, 0x7100005f, 0x9a801400, 0xeb01009f, 0x91004063, 0xeb05007f, 0xd2800000]

theorem words_ok.all : (words_ok.words.all (fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i) = true) ∧
    ([(0, 23, 23#19), (7, 22, 15#19), (11, 5, 524282#19), (18, 14, 524284#19), (21, 8, 524275#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true) := by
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

theorem edges_ok : [(0, 23, 23#19), (7, 22, 15#19), (11, 5, 524282#19), (18, 14, 524284#19), (21, 8, 524275#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true :=
  words_ok.all.2

theorem edge0 : Loop.edgeOK listing 0 23 23#19 = true :=
  List.all_eq_true.mp edges_ok (0, 23, 23#19) (by decide)

theorem edge7 : Loop.edgeOK listing 7 22 15#19 = true :=
  List.all_eq_true.mp edges_ok (7, 22, 15#19) (by decide)

theorem edge11 : Loop.edgeOK listing 11 5 524282#19 = true :=
  List.all_eq_true.mp edges_ok (11, 5, 524282#19) (by decide)

theorem edge18 : Loop.edgeOK listing 18 14 524284#19 = true :=
  List.all_eq_true.mp edges_ok (18, 14, 524284#19) (by decide)

theorem edge21 : Loop.edgeOK listing 21 8 524275#19 = true :=
  List.all_eq_true.mp edges_ok (21, 8, 524275#19) (by decide)

namespace after5
def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 3, 3, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩

def after6 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after5 img t).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t).g)).1, (after5 img t).sp, some ((AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t).g)).2), (after5 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after6 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN plan E P 2 (site img 5) (site img 7)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step5 := stepAddGprTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 3, 3, 16, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
  have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  clear step5
  have step6 := stepSubsShiftTimed good det (s₀ := s) (g := (after5 img t).g)
    (sp := (after5 img t).sp) (fl := (after5 img t).fl) (V := (after5 img t).V) (⟨1, 0, 5, 0, 3, 31⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v6,_,r6,a6,s6⟩ := step6 v5 a5 s5
  have h6 := Recorded.noData (P := P) r6 det a5 (op := listing.op 6)
    (l.code 6 (by decide)) (l.planAt 6 (by decide))
    (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear step6 r5 r6 h5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end after5

namespace after7
def after7 (_img : Image) (t : StateSnap) : StateSnap :=
  t

def out (img : Image) (t : StateSnap) : StateSnap := (after7 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard7 : ∃ fl, t.fl = some fl ∧ condHolds 0 fl = false) :
    RecordedContractN plan E P 1 (site img 7) (site img 8)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  obtain ⟨v7,r7,a7,s7,h7⟩ := Loop.latch (P := P) (s := s) (t := t)
    l good det 7 22 ⟨15, 0⟩ false rfl edge7 cur snap guard7.choose_spec.1 guard7.choose_spec.2
  exact ⟨v7,r7,a7,s7,h7⟩

end after7

namespace after7.guard7
def after7 (_img : Image) (t : StateSnap) : StateSnap :=
  t

def out (img : Image) (t : StateSnap) : StateSnap := (after7 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard7 : ∃ fl, t.fl = some fl ∧ condHolds 0 fl = true) :
    RecordedContractN plan E P 1 (site img 7) (site img 22)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  obtain ⟨v7,r7,a7,s7,h7⟩ := Loop.latch (P := P) (s := s) (t := t)
    l good det 7 22 ⟨15, 0⟩ true rfl edge7 cur snap guard7.choose_spec.1 guard7.choose_spec.2
  exact ⟨v7,r7,a7,s7,h7⟩

end after7.guard7

namespace after8
def after8 (_img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d8)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap := (after8 img t d8)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 32)
    (span8 : SpanAt P ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 4)
    (perm8 : ReadOK s t.V ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 d8) :
    RecordedContractN plan E P 1 (site img 8) (site img 9)
      (atSnap s t) (atSnap s (out img t d8)) := by
  intro u cur snap
  have mem8Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12)))) ⟨0,3,3,1⟩ (d8)
    ((l).code 8 (by decide)) ((l).code 9 (by decide))
    (word_continues 8 (by decide)) (word_noRaise 8 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm8) (beq_iff_eq.mpr (span8).aligned)
  have mem8 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after8 img t d8)) (rn := 3) (ix := none) (wr := false)
    (size := 4) (off := BitVec.ofInt 64 (12)) (b := ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))))
    ((l).planAt 8 (by decide)) (det) ((l).code 8 (by decide))
    (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span8) ⟨rfl,(d8),(perm8)⟩ mem8Timed
  obtain ⟨v8,r8,a8,s8,h8⟩ := mem8 u cur snap
  clear mem8Timed mem8
  exact ⟨v8,r8,a8,s8,h8⟩

end after8

namespace after9.guard9
def after9 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after9 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard9 : (!cbzIsZero 0 1 t.g) = true) :
    RecordedContractN plan E P 1 (site img 9) (site img 5)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have eq9 : Table.destination (Layout.pc (img.zerosPC) listing 9) 524284#19 = Layout.pc (img.zerosPC) listing 5 :=
    bcond_taken_eq (img.zerosPC) listing.entry 9 5 524284 (by decide +kernel)
  have step9 := stepCbnzTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) ⟨0, 524284, 1⟩
    (l.code 9 (by decide)) (l.code 5 (by decide))
    (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.zerosPC) listing 9) 524284#19).toNat < 2 ^ 55
        rw [eq9]
        have := good.low _ _ (l.code 5 (by decide))
        omega)
    (by dsimp only; rw [guard9]; exact eq9)
  obtain ⟨v9,_,r9,a9,s9⟩ := step9 u cur snap
  have h9 := Recorded.noData (P := P) r9 det cur (op := listing.op 9)
    (l.code 9 (by decide)) (l.planAt 9 (by decide))
    (word_continues 9 (by decide)).ne (word_noRaise 9 (by decide)) rfl
  clear eq9 step9
  exact ⟨v9,r9,a9,s9,h9⟩

end after9.guard9

namespace after9
def after9 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after10 (img : Image) (t : StateSnap) (d10 : BitVec 32) : StateSnap :=
  (⟨(((after9 img t)).g.setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d10)))), ((after9 img t)).sp, ((after9 img t)).fl, ((after9 img t)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d10 : BitVec 32) : StateSnap := (after10 img t d10)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d10 : BitVec 32)
    (guard9 : (!cbzIsZero 0 1 t.g) = false)
    (span10 : SpanAt P ((baseOf ((after9 img t)).g ((after9 img t)).sp 3 + BitVec.ofInt 64 (8))) 4 4)
    (perm10 : ReadOK s (after9 img t).V ((baseOf ((after9 img t)).g ((after9 img t)).sp 3 + BitVec.ofInt 64 (8))) 4 d10) :
    RecordedContractN plan E P 2 (site img 9) (site img 11)
      (atSnap s t) (atSnap s (out img t d10)) := by
  intro u cur snap
  have eq9 : Table.destination (Layout.pc (img.zerosPC) listing 9) 524284#19 = Layout.pc (img.zerosPC) listing 5 :=
    bcond_taken_eq (img.zerosPC) listing.entry 9 5 524284 (by decide +kernel)
  have step9 := stepCbnzTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) ⟨0, 524284, 1⟩
    (l.code 9 (by decide)) (l.code 10 (by decide))
    (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.zerosPC) listing 9) 524284#19).toNat < 2 ^ 55
        rw [eq9]
        have := good.low _ _ (l.code 5 (by decide))
        omega)
    (by dsimp only; rw [guard9]; simp [Layout.pc, BitVec.add_assoc])
  obtain ⟨v9,_,r9,a9,s9⟩ := step9 u cur snap
  have h9 := Recorded.noData (P := P) r9 det cur (op := listing.op 9)
    (l.code 9 (by decide)) (l.planAt 9 (by decide))
    (word_continues 9 (by decide)).ne (word_noRaise 9 (by decide)) rfl
  clear eq9 step9
  have mem10Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after9 img t)).g) (sp := ((after9 img t)).sp) (fl := ((after9 img t)).fl) (V := ((after9 img t)).V)
    (b := ((baseOf ((after9 img t)).g ((after9 img t)).sp 3 + BitVec.ofInt 64 (8)))) ⟨0,2,3,4⟩ (d10)
    ((l).code 10 (by decide)) ((l).code 11 (by decide))
    (word_continues 10 (by decide)) (word_noRaise 10 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm10) (beq_iff_eq.mpr (span10).aligned)
  have mem10 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after9 img t)) (z := (after10 img t d10)) (rn := 3) (ix := none) (wr := false)
    (size := 4) (off := BitVec.ofInt 64 (8)) (b := ((baseOf ((after9 img t)).g ((after9 img t)).sp 3 + BitVec.ofInt 64 (8))))
    ((l).planAt 10 (by decide)) (det) ((l).code 10 (by decide))
    (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span10) ⟨rfl,(d10),(perm10)⟩ mem10Timed
  obtain ⟨v10,r10,a10,s10,h10⟩ := mem10 v9 a9 s9
  have run10 := r9.append r10
  have log10 := h9.append h10
  clear mem10Timed mem10 r9 r10 h9 h10 a9 s9
  exact ⟨v10,run10,a10,s10,log10⟩

end after9

namespace after11.guard11
def after11 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after11 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard11 : cbzIsZero 0 4 t.g = true) :
    RecordedContractN plan E P 1 (site img 11) (site img 5)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  obtain ⟨v11,r11,a11,s11,h11⟩ := Loop.guardStep (P := P) (s := s) (t := t)
    l good det 11 5 ⟨0, 524282, 4⟩ true rfl edge11 cur snap guard11
  exact ⟨v11,r11,a11,s11,h11⟩

end after11.guard11

namespace after14
def after14 (_img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d14)))).setIfInBounds 1 ((((baseOf (t).g (t).sp 1))) + BitVec.ofInt 64 (1)), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after15 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after14 img t d14).g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 2, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 15) (after14 img t d14).g (after14 img t d14).sp 0#4)).1, (after14 img t d14).sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 2, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 15) (after14 img t d14).g (after14 img t d14).sp 0#4)).2), (after14 img t d14).V⟩

def out (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap := (after15 img t d14)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d14 : BitVec 8)
    (span14 : SpanAt P ((baseOf (t).g (t).sp 1)) 1 1)
    (perm14 : ReadOK s t.V ((baseOf (t).g (t).sp 1)) 1 d14) :
    RecordedContractN plan E P 2 (site img 14) (site img 16)
      (atSnap s t) (atSnap s (out img t d14)) := by
  intro u cur snap
  have mem14Timed := stepLdrbPostTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 1))) ⟨1,1,2⟩ (d14)
    ((l).code 14 (by decide)) ((l).code 15 (by decide))
    (word_continues 14 (by decide)) (word_noRaise 14 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (perm14)
  have mem14 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after14 img t d14)) (rn := 1) (ix := none) (wr := false)
    (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (t).g (t).sp 1)))
    ((l).planAt 14 (by decide)) (det) ((l).code 14 (by decide))
    (word_continues 14 (by decide)) (word_noRaise 14 (by decide)) rfl
    ((BitVec.add_zero _).trans (rfl : (baseOf (t).g (t).sp 1) = (((baseOf (t).g (t).sp 1))))) (fun h => absurd h (by decide)) (by decide) (span14) ⟨rfl,(d14),(perm14)⟩ mem14Timed
  obtain ⟨v14,r14,a14,s14,h14⟩ := mem14 u cur snap
  clear mem14Timed mem14
  have step15 := stepSubsImmTimed good det (s₀ := s) (g := (after14 img t d14).g)
    (sp := (after14 img t d14).sp) (fl := (after14 img t d14).fl) (V := (after14 img t d14).V) (⟨0, 31, 2, 0, 0⟩) (l.code 15 (by decide)) (l.code 16 (by decide)) (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v15,_,r15,a15,s15⟩ := step15 v14 a14 s14
  have h15 := Recorded.noData (P := P) r15 det a14 (op := listing.op 15)
    (l.code 15 (by decide)) (l.planAt 15 (by decide))
    (word_continues 15 (by decide)).ne (word_noRaise 15 (by decide)) rfl
  have run15 := r14.append r15
  have log15 := h14.append h15
  clear step15 r14 r15 h14 h15 a14 s14
  exact ⟨v15,run15,a15,s15,log15⟩

end after14

namespace after17
def after17 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr t.g)).2), t.V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after17 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN plan E P 1 (site img 17) (site img 18)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step17 := stepSubsShiftTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 1, 0, 4, 31⟩) (l.code 17 (by decide)) (l.code 18 (by decide)) (word_continues 17 (by decide)) (word_noRaise 17 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v17,_,r17,a17,s17⟩ := step17 u cur snap
  have h17 := Recorded.noData (P := P) r17 det cur (op := listing.op 17)
    (l.code 17 (by decide)) (l.planAt 17 (by decide))
    (word_continues 17 (by decide)).ne (word_noRaise 17 (by decide)) rfl
  clear step17
  exact ⟨v17,r17,a17,s17,h17⟩

end after17

namespace after18
def after18 (_img : Image) (t : StateSnap) : StateSnap :=
  t

def after19 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after18 img t).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 3, 3, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 19) (after18 img t).g (after18 img t).sp 0#4)).1, (after18 img t).sp, (after18 img t).fl, (after18 img t).V⟩

def after20 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after19 img t).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after19 img t).g)).1, (after19 img t).sp, some ((AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after19 img t).g)).2), (after19 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after20 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard18 : ∃ fl, t.fl = some fl ∧ condHolds 1 fl = false) :
    RecordedContractN plan E P 3 (site img 18) (site img 21)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  obtain ⟨v18,r18,a18,s18,h18⟩ := Loop.latch (P := P) (s := s) (t := t)
    l good det 18 14 ⟨524284, 1⟩ false rfl edge18 cur snap guard18.choose_spec.1 guard18.choose_spec.2
  have step19 := stepAddGprTimed good det (s₀ := s) (g := (after18 img t).g)
    (sp := (after18 img t).sp) (fl := (after18 img t).fl) (V := (after18 img t).V) (⟨1, 3, 3, 16, 0⟩) (l.code 19 (by decide)) (l.code 20 (by decide)) (word_continues 19 (by decide)) (word_noRaise 19 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v19,_,r19,a19,s19⟩ := step19 v18 a18 s18
  have h19 := Recorded.noData (P := P) r19 det a18 (op := listing.op 19)
    (l.code 19 (by decide)) (l.planAt 19 (by decide))
    (word_continues 19 (by decide)).ne (word_noRaise 19 (by decide)) rfl
  have run19 := r18.append r19
  have log19 := h18.append h19
  clear step19 r18 r19 h18 h19 a18 s18
  have step20 := stepSubsShiftTimed good det (s₀ := s) (g := (after19 img t).g)
    (sp := (after19 img t).sp) (fl := (after19 img t).fl) (V := (after19 img t).V) (⟨1, 0, 5, 0, 3, 31⟩) (l.code 20 (by decide)) (l.code 21 (by decide)) (word_continues 20 (by decide)) (word_noRaise 20 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v20,_,r20,a20,s20⟩ := step20 v19 a19 s19
  have h20 := Recorded.noData (P := P) r20 det a19 (op := listing.op 20)
    (l.code 20 (by decide)) (l.planAt 20 (by decide))
    (word_continues 20 (by decide)).ne (word_noRaise 20 (by decide)) rfl
  have run20 := run19.append r20
  have log20 := log19.append h20
  clear step20 run19 r20 log19 h20 a19 s19
  exact ⟨v20,run20,a20,s20,log20⟩

end after18

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after23 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after0 img t).g), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after23 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : cbzIsZero 1 1 t.g = true) :
    RecordedContractN plan E P 2 (site img 0) (site img 24)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := t)
    l good det 0 23 ⟨1, 23, 1⟩ true rfl edge0 cur snap guard0
  have step23 := stepMovzTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨1, 0, 0, 0⟩) (l.code 23 (by decide)) (l.code 24 (by decide)) (word_continues 23 (by decide)) (word_noRaise 23 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v23,_,r23,a23,s23⟩ := step23 v0 a0 s0
  have h23 := Recorded.noData (P := P) r23 det a0 (op := listing.op 23)
    (l.code 23 (by decide)) (l.planAt 23 (by decide))
    (word_continues 23 (by decide)).ne (word_noRaise 23 (by decide)) rfl
  have run23 := r0.append r23
  have log23 := h0.append h23
  clear step23 r0 r23 h0 h23 a0 s0
  exact ⟨v23,run23,a23,s23,log23⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 3⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 3⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after0 img t).g)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after1 img t).g), (after1 img t).sp, (after1 img t).fl, (after1 img t).V⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after2 img t).g.setIfInBounds 5 (AddSubShift.result false false (⟨1, 0, 1, 4, 3, 5⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t).g)).1, (after2 img t).sp, (after2 img t).fl, (after2 img t).V⟩

def after4 (img : Image) (t : StateSnap) : StateSnap :=
  { (after3 img t) with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after4 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : cbzIsZero 1 1 t.g = false) :
    RecordedContractN plan E P 5 (site img 0) (site img 8)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := t)
    l good det 0 23 ⟨1, 23, 1⟩ false rfl edge0 cur snap guard0
  have step1 := stepOrrTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨1, 0, 0, 0, 31, 3⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear step1 r0 r1 h0 h1 a0 s0
  have step2 := stepMovzTimed good det (s₀ := s) (g := (after1 img t).g)
    (sp := (after1 img t).sp) (fl := (after1 img t).fl) (V := (after1 img t).V) (⟨1, 0, 0, 0⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear step2 run1 r2 log1 h2 a1 s1
  have step3 := stepAddShiftTimed good det (s₀ := s) (g := (after2 img t).g)
    (sp := (after2 img t).sp) (fl := (after2 img t).fl) (V := (after2 img t).V) (⟨1, 0, 1, 4, 3, 5⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v3,_,r3,a3,s3⟩ := step3 v2 a2 s2
  have h3 := Recorded.noData (P := P) r3 det a2 (op := listing.op 3)
    (l.code 3 (by decide)) (l.planAt 3 (by decide))
    (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear step3 run2 r3 log2 h3 a2 s2
  have eq4 : Table.destination (Layout.pc (img.zerosPC) listing 4) 4 = Layout.pc (img.zerosPC) listing 8 :=
    jump_taken_eq (img.zerosPC) listing.entry 4 8 4 (by decide +kernel)
  obtain ⟨v4,r4,a4,s4,h4⟩ := Recorded.jump (P := P) good det 4
    (l.code 4 (by decide)) (l.code 8 (by decide)) (l.planAt 4 (by decide))
    (word_continues 4 (by decide)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [eq4]; have := good.low _ _ (l.code 8 (by decide)); omega)
    eq4 a3 s3
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear eq4 run3 r4 log3 h4 a3 s3
  exact ⟨v4,run4,a4,s4,log4⟩

end path1

namespace path2
def after8 (_img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d8)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  { (after8 img t d8) with fl := none }

def after5 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  ⟨(after9 img t d8).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 3, 3, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) (after9 img t d8).g (after9 img t d8).sp 0#4)).1, (after9 img t d8).sp, (after9 img t d8).fl, (after9 img t d8).V⟩

def after6 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  ⟨(after5 img t d8).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d8).g)).1, (after5 img t d8).sp, some ((AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d8).g)).2), (after5 img t d8).V⟩

def after7 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  (after6 img t d8)

def out (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap := (after7 img t d8)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 32)
    (span8 : SpanAt P ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 4)
    (perm8 : ReadOK s t.V ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 d8)
    (guard9 : (!cbzIsZero 0 1 (after8 img t d8).g) = true)
    (guard7 : ∃ fl, (after6 img t d8).fl = some fl ∧ condHolds 0 fl = true) :
    RecordedContractN plan E P 5 (site img 8) (site img 22)
      (atSnap s t) (atSnap s (out img t d8)) := by
  intro u cur snap
  obtain ⟨v8,r8,a8,s8,h8⟩ := after8.body l good det s P t d8 span8 perm8 u cur snap
  obtain ⟨v9,r9,a9,s9,h9⟩ := after9.guard9.body l good det s P (after8 img t d8) guard9 v8 a8 s8
  have run9 := r8.append r9
  have log9 := h8.append h9
  clear r8 r9 h8 h9 a8 s8
  obtain ⟨v6,r6,a6,s6,h6⟩ := after5.body l good det s P (after9 img t d8) v9 a9 s9
  have run6 := run9.append r6
  have log6 := log9.append h6
  clear run9 r6 log9 h6 a9 s9
  obtain ⟨v7,r7,a7,s7,h7⟩ := after7.guard7.body l good det s P (after6 img t d8) guard7 v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path2

namespace path3
def after8 (_img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d8)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  { (after8 img t d8) with fl := none }

def after5 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  ⟨(after9 img t d8).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 3, 3, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) (after9 img t d8).g (after9 img t d8).sp 0#4)).1, (after9 img t d8).sp, (after9 img t d8).fl, (after9 img t d8).V⟩

def after6 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  ⟨(after5 img t d8).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d8).g)).1, (after5 img t d8).sp, some ((AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d8).g)).2), (after5 img t d8).V⟩

def after7 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  (after6 img t d8)

def out (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap := (after7 img t d8)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 32)
    (span8 : SpanAt P ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 4)
    (perm8 : ReadOK s t.V ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 d8)
    (guard9 : (!cbzIsZero 0 1 (after8 img t d8).g) = true)
    (guard7 : ∃ fl, (after6 img t d8).fl = some fl ∧ condHolds 0 fl = false) :
    RecordedContractN plan E P 5 (site img 8) (site img 8)
      (atSnap s t) (atSnap s (out img t d8)) := by
  intro u cur snap
  obtain ⟨v8,r8,a8,s8,h8⟩ := after8.body l good det s P t d8 span8 perm8 u cur snap
  obtain ⟨v9,r9,a9,s9,h9⟩ := after9.guard9.body l good det s P (after8 img t d8) guard9 v8 a8 s8
  have run9 := r8.append r9
  have log9 := h8.append h9
  clear r8 r9 h8 h9 a8 s8
  obtain ⟨v6,r6,a6,s6,h6⟩ := after5.body l good det s P (after9 img t d8) v9 a9 s9
  have run6 := run9.append r6
  have log6 := log9.append h6
  clear run9 r6 log9 h6 a9 s9
  obtain ⟨v7,r7,a7,s7,h7⟩ := after7.body l good det s P (after6 img t d8) guard7 v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path3

namespace path4
def after8 (_img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d8)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  { (after8 img t d8) with fl := none }

def after10 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  (⟨(((after9 img t d8)).g.setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d10)))), ((after9 img t d8)).sp, ((after9 img t d8)).fl, ((after9 img t d8)).V⟩ : StateSnap)

def after11 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  { (after10 img t d8 d10) with fl := none }

def after5 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  ⟨(after11 img t d8 d10).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 3, 3, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) (after11 img t d8 d10).g (after11 img t d8 d10).sp 0#4)).1, (after11 img t d8 d10).sp, (after11 img t d8 d10).fl, (after11 img t d8 d10).V⟩

def after6 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  ⟨(after5 img t d8 d10).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d8 d10).g)).1, (after5 img t d8 d10).sp, some ((AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d8 d10).g)).2), (after5 img t d8 d10).V⟩

def after7 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  (after6 img t d8 d10)

def out (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap := (after7 img t d8 d10)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32)
    (span8 : SpanAt P ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 4)
    (perm8 : ReadOK s t.V ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 d8)
    (guard9 : (!cbzIsZero 0 1 (after8 img t d8).g) = false)
    (span10 : SpanAt P ((baseOf ((after9 img t d8)).g ((after9 img t d8)).sp 3 + BitVec.ofInt 64 (8))) 4 4)
    (perm10 : ReadOK s (after9 img t d8).V ((baseOf ((after9 img t d8)).g ((after9 img t d8)).sp 3 + BitVec.ofInt 64 (8))) 4 d10)
    (guard11 : cbzIsZero 0 4 (after10 img t d8 d10).g = true)
    (guard7 : ∃ fl, (after6 img t d8 d10).fl = some fl ∧ condHolds 0 fl = true) :
    RecordedContractN plan E P 7 (site img 8) (site img 22)
      (atSnap s t) (atSnap s (out img t d8 d10)) := by
  intro u cur snap
  obtain ⟨v8,r8,a8,s8,h8⟩ := after8.body l good det s P t d8 span8 perm8 u cur snap
  obtain ⟨v10,r10,a10,s10,h10⟩ := after9.body l good det s P (after8 img t d8) d10 guard9 span10 perm10 v8 a8 s8
  have run10 := r8.append r10
  have log10 := h8.append h10
  clear r8 r10 h8 h10 a8 s8
  obtain ⟨v11,r11,a11,s11,h11⟩ := after11.guard11.body l good det s P (after10 img t d8 d10) guard11 v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear run10 r11 log10 h11 a10 s10
  obtain ⟨v6,r6,a6,s6,h6⟩ := after5.body l good det s P (after11 img t d8 d10) v11 a11 s11
  have run6 := run11.append r6
  have log6 := log11.append h6
  clear run11 r6 log11 h6 a11 s11
  obtain ⟨v7,r7,a7,s7,h7⟩ := after7.guard7.body l good det s P (after6 img t d8 d10) guard7 v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path4

namespace path5
def after8 (_img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d8)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  { (after8 img t d8) with fl := none }

def after10 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  (⟨(((after9 img t d8)).g.setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d10)))), ((after9 img t d8)).sp, ((after9 img t d8)).fl, ((after9 img t d8)).V⟩ : StateSnap)

def after11 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  { (after10 img t d8 d10) with fl := none }

def after5 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  ⟨(after11 img t d8 d10).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 3, 3, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) (after11 img t d8 d10).g (after11 img t d8 d10).sp 0#4)).1, (after11 img t d8 d10).sp, (after11 img t d8 d10).fl, (after11 img t d8 d10).V⟩

def after6 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  ⟨(after5 img t d8 d10).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d8 d10).g)).1, (after5 img t d8 d10).sp, some ((AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d8 d10).g)).2), (after5 img t d8 d10).V⟩

def after7 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  (after6 img t d8 d10)

def out (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap := (after7 img t d8 d10)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32)
    (span8 : SpanAt P ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 4)
    (perm8 : ReadOK s t.V ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 d8)
    (guard9 : (!cbzIsZero 0 1 (after8 img t d8).g) = false)
    (span10 : SpanAt P ((baseOf ((after9 img t d8)).g ((after9 img t d8)).sp 3 + BitVec.ofInt 64 (8))) 4 4)
    (perm10 : ReadOK s (after9 img t d8).V ((baseOf ((after9 img t d8)).g ((after9 img t d8)).sp 3 + BitVec.ofInt 64 (8))) 4 d10)
    (guard11 : cbzIsZero 0 4 (after10 img t d8 d10).g = true)
    (guard7 : ∃ fl, (after6 img t d8 d10).fl = some fl ∧ condHolds 0 fl = false) :
    RecordedContractN plan E P 7 (site img 8) (site img 8)
      (atSnap s t) (atSnap s (out img t d8 d10)) := by
  intro u cur snap
  obtain ⟨v8,r8,a8,s8,h8⟩ := after8.body l good det s P t d8 span8 perm8 u cur snap
  obtain ⟨v10,r10,a10,s10,h10⟩ := after9.body l good det s P (after8 img t d8) d10 guard9 span10 perm10 v8 a8 s8
  have run10 := r8.append r10
  have log10 := h8.append h10
  clear r8 r10 h8 h10 a8 s8
  obtain ⟨v11,r11,a11,s11,h11⟩ := after11.guard11.body l good det s P (after10 img t d8 d10) guard11 v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear run10 r11 log10 h11 a10 s10
  obtain ⟨v6,r6,a6,s6,h6⟩ := after5.body l good det s P (after11 img t d8 d10) v11 a11 s11
  have run6 := run11.append r6
  have log6 := log11.append h6
  clear run11 r6 log11 h6 a11 s11
  obtain ⟨v7,r7,a7,s7,h7⟩ := after7.body l good det s P (after6 img t d8 d10) guard7 v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path5

namespace path6
def after8 (_img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d8)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after9 (img : Image) (t : StateSnap) (d8 : BitVec 32) : StateSnap :=
  { (after8 img t d8) with fl := none }

def after10 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  (⟨(((after9 img t d8)).g.setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d10)))), ((after9 img t d8)).sp, ((after9 img t d8)).fl, ((after9 img t d8)).V⟩ : StateSnap)

def after11 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) : StateSnap :=
  { (after10 img t d8 d10) with fl := none }

def after12 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) (d12 : BitVec 64) : StateSnap :=
  (⟨(((after11 img t d8 d10)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d12)))), ((after11 img t d8 d10)).sp, ((after11 img t d8 d10)).fl, ((after11 img t d8 d10)).V⟩ : StateSnap)

def after13 (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) (d12 : BitVec 64) : StateSnap :=
  ⟨(after12 img t d8 d10 d12).g.setIfInBounds 4 (extendedValue false (AddSubExtend.Add.operands (⟨1, 4, 2, 0, 1, 4⟩)) (after12 img t d8 d10 d12).g (after12 img t d8 d10 d12).sp).1, (after12 img t d8 d10 d12).sp, (after12 img t d8 d10 d12).fl, (after12 img t d8 d10 d12).V⟩

def out (img : Image) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) (d12 : BitVec 64) : StateSnap := (after13 img t d8 d10 d12)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d8 : BitVec 32) (d10 : BitVec 32) (d12 : BitVec 64)
    (span8 : SpanAt P ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 4)
    (perm8 : ReadOK s t.V ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (12))) 4 d8)
    (guard9 : (!cbzIsZero 0 1 (after8 img t d8).g) = false)
    (span10 : SpanAt P ((baseOf ((after9 img t d8)).g ((after9 img t d8)).sp 3 + BitVec.ofInt 64 (8))) 4 4)
    (perm10 : ReadOK s (after9 img t d8).V ((baseOf ((after9 img t d8)).g ((after9 img t d8)).sp 3 + BitVec.ofInt 64 (8))) 4 d10)
    (guard11 : cbzIsZero 0 4 (after10 img t d8 d10).g = false)
    (span12 : SpanAt P ((baseOf ((after11 img t d8 d10)).g ((after11 img t d8 d10)).sp 3 + BitVec.ofInt 64 (0))) 8 8)
    (perm12 : ReadOK s (after11 img t d8 d10).V ((baseOf ((after11 img t d8 d10)).g ((after11 img t d8 d10)).sp 3 + BitVec.ofInt 64 (0))) 8 d12) :
    RecordedContractN plan E P 6 (site img 8) (site img 14)
      (atSnap s t) (atSnap s (out img t d8 d10 d12)) := by
  intro u cur snap
  obtain ⟨v8,r8,a8,s8,h8⟩ := after8.body l good det s P t d8 span8 perm8 u cur snap
  obtain ⟨v10,r10,a10,s10,h10⟩ := after9.body l good det s P (after8 img t d8) d10 guard9 span10 perm10 v8 a8 s8
  have run10 := r8.append r10
  have log10 := h8.append h10
  clear r8 r10 h8 h10 a8 s8
  obtain ⟨v11,r11,a11,s11,h11⟩ := Loop.guardStep (P := P) (s := s) (t := (after10 img t d8 d10))
    l good det 11 5 ⟨0, 524282, 4⟩ false rfl edge11 a10 s10 guard11
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear run10 r11 log10 h11 a10 s10
  have mem12Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after11 img t d8 d10)).g) (sp := ((after11 img t d8 d10)).sp) (fl := ((after11 img t d8 d10)).fl) (V := ((after11 img t d8 d10)).V)
    (b := ((baseOf ((after11 img t d8 d10)).g ((after11 img t d8 d10)).sp 3 + BitVec.ofInt 64 (0)))) ⟨1,0,3,1⟩ (d12)
    ((l).code 12 (by decide)) ((l).code 13 (by decide))
    (word_continues 12 (by decide)) (word_noRaise 12 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm12) (beq_iff_eq.mpr (span12).aligned)
  have mem12 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after11 img t d8 d10)) (z := (after12 img t d8 d10 d12)) (rn := 3) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after11 img t d8 d10)).g ((after11 img t d8 d10)).sp 3 + BitVec.ofInt 64 (0))))
    ((l).planAt 12 (by decide)) (det) ((l).code 12 (by decide))
    (word_continues 12 (by decide)) (word_noRaise 12 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span12) ⟨rfl,(d12),(perm12)⟩ mem12Timed
  obtain ⟨v12,r12,a12,s12,h12⟩ := mem12 v11 a11 s11
  have run12 := run11.append r12
  have log12 := log11.append h12
  clear mem12Timed mem12 run11 r12 log11 h12 a11 s11
  have step13 := stepAddExtendGprTimed good det (s₀ := s) (g := (after12 img t d8 d10 d12).g)
    (sp := (after12 img t d8 d10 d12).sp) (fl := (after12 img t d8 d10 d12).fl) (V := (after12 img t d8 d10 d12).V) (⟨1, 4, 2, 0, 1, 4⟩) (l.code 13 (by decide)) (l.code 14 (by decide)) (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v13,_,r13,a13,s13⟩ := step13 v12 a12 s12
  have h13 := Recorded.noData (P := P) r13 det a12 (op := listing.op 13)
    (l.code 13 (by decide)) (l.planAt 13 (by decide))
    (word_continues 13 (by decide)).ne (word_noRaise 13 (by decide)) rfl
  have run13 := run12.append r13
  have log13 := log12.append h13
  clear step13 run12 r13 log12 h13 a12 s12
  exact ⟨v13,run13,a13,s13,log13⟩

end path6

namespace path7
def after14 (_img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d14)))).setIfInBounds 1 ((((baseOf (t).g (t).sp 1))) + BitVec.ofInt 64 (1)), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after15 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after14 img t d14).g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 2, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 15) (after14 img t d14).g (after14 img t d14).sp 0#4)).1, (after14 img t d14).sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 2, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 15) (after14 img t d14).g (after14 img t d14).sp 0#4)).2), (after14 img t d14).V⟩

def after16 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after15 img t d14).g.setIfInBounds (Conditional.Csinc.operands (⟨1, 0, 1, 0, 0⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands (⟨1, 0, 1, 0, 0⟩)) (snapRegs (site img 16) (after15 img t d14).g (after15 img t d14).sp ((after15 img t d14).fl.getD 0#4))), (after15 img t d14).sp, some ((after15 img t d14).fl.getD 0#4), (after15 img t d14).V⟩

def after17 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after16 img t d14).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after16 img t d14).g)).1, (after16 img t d14).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after16 img t d14).g)).2), (after16 img t d14).V⟩

def after18 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  (after17 img t d14)

def out (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap := (after18 img t d14)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d14 : BitVec 8)
    (span14 : SpanAt P ((baseOf (t).g (t).sp 1)) 1 1)
    (perm14 : ReadOK s t.V ((baseOf (t).g (t).sp 1)) 1 d14)
    (guard18 : ∃ fl, (after17 img t d14).fl = some fl ∧ condHolds 1 fl = true) :
    RecordedContractN plan E P 5 (site img 14) (site img 14)
      (atSnap s t) (atSnap s (out img t d14)) := by
  intro u cur snap
  obtain ⟨v15,r15,a15,s15,h15⟩ := after14.body l good det s P t d14 span14 perm14 u cur snap
  have step16 := stepCsincTimed good det (s₀ := s) (g := (after15 img t d14).g)
    (sp := (after15 img t d14).sp) (fl := ((after15 img t d14).fl.getD 0#4)) (V := (after15 img t d14).V) (⟨1, 0, 1, 0, 0⟩) (l.code 16 (by decide)) (l.code 17 (by decide)) (word_continues 16 (by decide)) (word_noRaise 16 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v16,_,r16,a16,s16⟩ := step16 v15 a15 s15
  have h16 := Recorded.noData (P := P) r16 det a15 (op := listing.op 16)
    (l.code 16 (by decide)) (l.planAt 16 (by decide))
    (word_continues 16 (by decide)).ne (word_noRaise 16 (by decide)) rfl
  have run16 := r15.append r16
  have log16 := h15.append h16
  clear step16 r15 r16 h15 h16 a15 s15
  obtain ⟨v17,r17,a17,s17,h17⟩ := after17.body l good det s P (after16 img t d14) v16 a16 s16
  have run17 := run16.append r17
  have log17 := log16.append h17
  clear run16 r17 log16 h17 a16 s16
  obtain ⟨v18,r18,a18,s18,h18⟩ := Loop.latch (P := P) (s := s) (t := (after17 img t d14))
    l good det 18 14 ⟨524284, 1⟩ true rfl edge18 a17 s17 guard18.choose_spec.1 guard18.choose_spec.2
  have run18 := run17.append r18
  have log18 := log17.append h18
  clear run17 r18 log17 h18 a17 s17
  exact ⟨v18,run18,a18,s18,log18⟩

end path7

namespace path8
def after14 (_img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d14)))).setIfInBounds 1 ((((baseOf (t).g (t).sp 1))) + BitVec.ofInt 64 (1)), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after15 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after14 img t d14).g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 2, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 15) (after14 img t d14).g (after14 img t d14).sp 0#4)).1, (after14 img t d14).sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 2, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 15) (after14 img t d14).g (after14 img t d14).sp 0#4)).2), (after14 img t d14).V⟩

def after16 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after15 img t d14).g.setIfInBounds (Conditional.Csinc.operands (⟨1, 0, 1, 0, 0⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands (⟨1, 0, 1, 0, 0⟩)) (snapRegs (site img 16) (after15 img t d14).g (after15 img t d14).sp ((after15 img t d14).fl.getD 0#4))), (after15 img t d14).sp, some ((after15 img t d14).fl.getD 0#4), (after15 img t d14).V⟩

def after17 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after16 img t d14).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after16 img t d14).g)).1, (after16 img t d14).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after16 img t d14).g)).2), (after16 img t d14).V⟩

def after18 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  (after17 img t d14)

def after19 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after18 img t d14).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 3, 3, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 19) (after18 img t d14).g (after18 img t d14).sp 0#4)).1, (after18 img t d14).sp, (after18 img t d14).fl, (after18 img t d14).V⟩

def after20 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after19 img t d14).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after19 img t d14).g)).1, (after19 img t d14).sp, some ((AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after19 img t d14).g)).2), (after19 img t d14).V⟩

def after21 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  (after20 img t d14)

def out (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap := (after21 img t d14)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d14 : BitVec 8)
    (span14 : SpanAt P ((baseOf (t).g (t).sp 1)) 1 1)
    (perm14 : ReadOK s t.V ((baseOf (t).g (t).sp 1)) 1 d14)
    (guard18 : ∃ fl, (after17 img t d14).fl = some fl ∧ condHolds 1 fl = false)
    (guard21 : ∃ fl, (after20 img t d14).fl = some fl ∧ condHolds 1 fl = true) :
    RecordedContractN plan E P 8 (site img 14) (site img 8)
      (atSnap s t) (atSnap s (out img t d14)) := by
  intro u cur snap
  obtain ⟨v15,r15,a15,s15,h15⟩ := after14.body l good det s P t d14 span14 perm14 u cur snap
  have step16 := stepCsincTimed good det (s₀ := s) (g := (after15 img t d14).g)
    (sp := (after15 img t d14).sp) (fl := ((after15 img t d14).fl.getD 0#4)) (V := (after15 img t d14).V) (⟨1, 0, 1, 0, 0⟩) (l.code 16 (by decide)) (l.code 17 (by decide)) (word_continues 16 (by decide)) (word_noRaise 16 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v16,_,r16,a16,s16⟩ := step16 v15 a15 s15
  have h16 := Recorded.noData (P := P) r16 det a15 (op := listing.op 16)
    (l.code 16 (by decide)) (l.planAt 16 (by decide))
    (word_continues 16 (by decide)).ne (word_noRaise 16 (by decide)) rfl
  have run16 := r15.append r16
  have log16 := h15.append h16
  clear step16 r15 r16 h15 h16 a15 s15
  obtain ⟨v17,r17,a17,s17,h17⟩ := after17.body l good det s P (after16 img t d14) v16 a16 s16
  have run17 := run16.append r17
  have log17 := log16.append h17
  clear run16 r17 log16 h17 a16 s16
  obtain ⟨v20,r20,a20,s20,h20⟩ := after18.body l good det s P (after17 img t d14) guard18 v17 a17 s17
  have run20 := run17.append r20
  have log20 := log17.append h20
  clear run17 r20 log17 h20 a17 s17
  obtain ⟨v21,r21,a21,s21,h21⟩ := Loop.latch (P := P) (s := s) (t := (after20 img t d14))
    l good det 21 8 ⟨524275, 1⟩ true rfl edge21 a20 s20 guard21.choose_spec.1 guard21.choose_spec.2
  have run21 := run20.append r21
  have log21 := log20.append h21
  clear run20 r21 log20 h21 a20 s20
  exact ⟨v21,run21,a21,s21,log21⟩

end path8

namespace path9
def after14 (_img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d14)))).setIfInBounds 1 ((((baseOf (t).g (t).sp 1))) + BitVec.ofInt 64 (1)), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after15 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after14 img t d14).g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 2, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 15) (after14 img t d14).g (after14 img t d14).sp 0#4)).1, (after14 img t d14).sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 31, 2, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 15) (after14 img t d14).g (after14 img t d14).sp 0#4)).2), (after14 img t d14).V⟩

def after16 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after15 img t d14).g.setIfInBounds (Conditional.Csinc.operands (⟨1, 0, 1, 0, 0⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.selectU true false (Conditional.Csinc.operands (⟨1, 0, 1, 0, 0⟩)) (snapRegs (site img 16) (after15 img t d14).g (after15 img t d14).sp ((after15 img t d14).fl.getD 0#4))), (after15 img t d14).sp, some ((after15 img t d14).fl.getD 0#4), (after15 img t d14).V⟩

def after17 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after16 img t d14).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after16 img t d14).g)).1, (after16 img t d14).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after16 img t d14).g)).2), (after16 img t d14).V⟩

def after18 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  (after17 img t d14)

def after19 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after18 img t d14).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 3, 3, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 19) (after18 img t d14).g (after18 img t d14).sp 0#4)).1, (after18 img t d14).sp, (after18 img t d14).fl, (after18 img t d14).V⟩

def after20 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  ⟨(after19 img t d14).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after19 img t d14).g)).1, (after19 img t d14).sp, some ((AddSubShift.result true true (⟨1, 0, 5, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after19 img t d14).g)).2), (after19 img t d14).V⟩

def after21 (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap :=
  (after20 img t d14)

def out (img : Image) (t : StateSnap) (d14 : BitVec 8) : StateSnap := (after21 img t d14)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d14 : BitVec 8)
    (span14 : SpanAt P ((baseOf (t).g (t).sp 1)) 1 1)
    (perm14 : ReadOK s t.V ((baseOf (t).g (t).sp 1)) 1 d14)
    (guard18 : ∃ fl, (after17 img t d14).fl = some fl ∧ condHolds 1 fl = false)
    (guard21 : ∃ fl, (after20 img t d14).fl = some fl ∧ condHolds 1 fl = false) :
    RecordedContractN plan E P 8 (site img 14) (site img 22)
      (atSnap s t) (atSnap s (out img t d14)) := by
  intro u cur snap
  obtain ⟨v15,r15,a15,s15,h15⟩ := after14.body l good det s P t d14 span14 perm14 u cur snap
  have step16 := stepCsincTimed good det (s₀ := s) (g := (after15 img t d14).g)
    (sp := (after15 img t d14).sp) (fl := ((after15 img t d14).fl.getD 0#4)) (V := (after15 img t d14).V) (⟨1, 0, 1, 0, 0⟩) (l.code 16 (by decide)) (l.code 17 (by decide)) (word_continues 16 (by decide)) (word_noRaise 16 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v16,_,r16,a16,s16⟩ := step16 v15 a15 s15
  have h16 := Recorded.noData (P := P) r16 det a15 (op := listing.op 16)
    (l.code 16 (by decide)) (l.planAt 16 (by decide))
    (word_continues 16 (by decide)).ne (word_noRaise 16 (by decide)) rfl
  have run16 := r15.append r16
  have log16 := h15.append h16
  clear step16 r15 r16 h15 h16 a15 s15
  obtain ⟨v17,r17,a17,s17,h17⟩ := after17.body l good det s P (after16 img t d14) v16 a16 s16
  have run17 := run16.append r17
  have log17 := log16.append h17
  clear run16 r17 log16 h17 a16 s16
  obtain ⟨v20,r20,a20,s20,h20⟩ := after18.body l good det s P (after17 img t d14) guard18 v17 a17 s17
  have run20 := run17.append r20
  have log20 := log17.append h20
  clear run17 r20 log17 h20 a17 s17
  obtain ⟨v21,r21,a21,s21,h21⟩ := Loop.latch (P := P) (s := s) (t := (after20 img t d14))
    l good det 21 8 ⟨524275, 1⟩ false rfl edge21 a20 s20 guard21.choose_spec.1 guard21.choose_spec.2
  have run21 := run20.append r21
  have log21 := log20.append h21
  clear run20 r21 log20 h21 a20 s20
  exact ⟨v21,run21,a21,s21,log21⟩

end path9

end CertiFFI.Card.Tests.Zeros.Steps.zeros
end
