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
namespace CertiFFI.Card.Tests.TrapNext
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  nextPC : BitVec 64

def image : Image := ⟨0x4000b0⟩

namespace Steps.next

def ops : Nat → Listing.Op
  | 0 => .ldrU ⟨0, 0, 0, 1⟩
  | 1 => .orr ⟨1, 0, 0, 0, 31, 2⟩
  | 2 => .movn ⟨0, 1, 32768, 3⟩
  | 3 => .subsShift ⟨0, 0, 3, 0, 1, 31⟩
  | 4 => .condBranch ⟨4, 0⟩
  | 5 => .addImm ⟨0, 0, 1, 1, 0⟩
  | 6 => .strU ⟨0, 0, 2, 0⟩
  | 7 => .ret ⟨30⟩
  | _ => .more (.brk ⟨1000⟩)

def listing : Listing.Text where
  entry := 0
  count := 9
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xb9400001, 0xaa0003e2, 0x12b00003, 0x6b03003f, 0x54000080, 0x11000420, 0xb9000040, 0xd65f03c0, 0xd4207d00] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 4 else if i = 6 then 4 else 1
abbrev site (img : Image) := Layout.pc img.nextPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.nextPC listing width

def accessPlan := Layout.plan (fun _ => image.nextPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.nextPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.next

end CertiFFI.Card.Tests.TrapNext

namespace CertiFFI.Card.Tests.TrapNext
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

end CertiFFI.Card.Tests.TrapNext

namespace CertiFFI.Card.Tests.TrapNext.Steps.next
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 5, 6]

abbrev words_ok.words : List (BitVec 32) := [0xb9400001, 0xaa0003e2, 0x12b00003, 0x6b03003f, 0x11000420, 0xb9000040]

theorem words_ok.all : (words_ok.words.all (fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i) = true) ∧
    ([(4, 8, 4#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true) := by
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

theorem edges_ok : [(4, 8, 4#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true :=
  words_ok.all.2

theorem edge4 : Loop.edgeOK listing 4 8 4#19 = true :=
  List.all_eq_true.mp edges_ok (4, 8, 4#19) (by decide)

namespace after0
def after0 (_img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d0)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after1 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after0 img t d0).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after0 img t d0).g)).1, (after0 img t d0).sp, (after0 img t d0).fl, (after0 img t d0).V⟩

def after2 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after1 img t d0).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_N (⟨0, 1, 32768, 3⟩) (after1 img t d0).g), (after1 img t d0).sp, (after1 img t d0).fl, (after1 img t d0).V⟩

def after3 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after2 img t d0).g.setIfInBounds 31 (AddSubShift.result true true (⟨0, 0, 3, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t d0).g)).1, (after2 img t d0).sp, some ((AddSubShift.result true true (⟨0, 0, 3, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t d0).g)).2), (after2 img t d0).V⟩

def out (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap := (after3 img t d0)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d0 : BitVec 32)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 4 4)
    (perm0 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 4 d0) :
    RecordedContractN plan E P 4 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t d0)) := by
  intro u cur snap
  have mem0Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0)))) ⟨0,0,0,1⟩ (d0)
    ((l).code 0 (by decide)) ((l).code 1 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm0) (beq_iff_eq.mpr (span0).aligned)
  have mem0 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after0 img t d0)) (rn := 0) (ix := none) (wr := false)
    (size := 4) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))))
    ((l).planAt 0 (by decide)) (det) ((l).code 0 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span0) ⟨rfl,(d0),(perm0)⟩ mem0Timed
  obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
  clear mem0Timed mem0
  have step1 := stepOrrTimed good det (s₀ := s) (g := (after0 img t d0).g)
    (sp := (after0 img t d0).sp) (fl := (after0 img t d0).fl) (V := (after0 img t d0).V) (⟨1, 0, 0, 0, 31, 2⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear step1 r0 r1 h0 h1 a0 s0
  have step2 := stepMovnTimed good det (s₀ := s) (g := (after1 img t d0).g)
    (sp := (after1 img t d0).sp) (fl := (after1 img t d0).fl) (V := (after1 img t d0).V) (⟨0, 1, 32768, 3⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear step2 run1 r2 log1 h2 a1 s1
  have step3 := stepSubsShiftTimed good det (s₀ := s) (g := (after2 img t d0).g)
    (sp := (after2 img t d0).sp) (fl := (after2 img t d0).fl) (V := (after2 img t d0).V) (⟨0, 0, 3, 0, 1, 31⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v3,_,r3,a3,s3⟩ := step3 v2 a2 s2
  have h3 := Recorded.noData (P := P) r3 det a2 (op := listing.op 3)
    (l.code 3 (by decide)) (l.planAt 3 (by decide))
    (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear step3 run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end after0

namespace path0
def after0 (_img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d0)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after1 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after0 img t d0).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after0 img t d0).g)).1, (after0 img t d0).sp, (after0 img t d0).fl, (after0 img t d0).V⟩

def after2 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after1 img t d0).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_N (⟨0, 1, 32768, 3⟩) (after1 img t d0).g), (after1 img t d0).sp, (after1 img t d0).fl, (after1 img t d0).V⟩

def after3 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after2 img t d0).g.setIfInBounds 31 (AddSubShift.result true true (⟨0, 0, 3, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t d0).g)).1, (after2 img t d0).sp, some ((AddSubShift.result true true (⟨0, 0, 3, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t d0).g)).2), (after2 img t d0).V⟩

def after4 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  (after3 img t d0)

def out (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap := (after4 img t d0)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d0 : BitVec 32)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 4 4)
    (perm0 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 4 d0)
    (guard4 : ∃ fl, (after3 img t d0).fl = some fl ∧ condHolds 0 fl = true) :
    RecordedContractN plan E P 5 (site img 0) (site img 8)
      (atSnap s t) (atSnap s (out img t d0)) := by
  intro u cur snap
  obtain ⟨v3,r3,a3,s3,h3⟩ := after0.body l good det s P t d0 span0 perm0 u cur snap
  obtain ⟨v4,r4,a4,s4,h4⟩ := Loop.latch (P := P) (s := s) (t := (after3 img t d0))
    l good det 4 8 ⟨4, 0⟩ true rfl edge4 a3 s3 guard4.choose_spec.1 guard4.choose_spec.2
  have run4 := r3.append r4
  have log4 := h3.append h4
  clear r3 r4 h3 h4 a3 s3
  exact ⟨v4,run4,a4,s4,log4⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d0)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after1 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after0 img t d0).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after0 img t d0).g)).1, (after0 img t d0).sp, (after0 img t d0).fl, (after0 img t d0).V⟩

def after2 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after1 img t d0).g.setIfInBounds 3 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_N (⟨0, 1, 32768, 3⟩) (after1 img t d0).g), (after1 img t d0).sp, (after1 img t d0).fl, (after1 img t d0).V⟩

def after3 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after2 img t d0).g.setIfInBounds 31 (AddSubShift.result true true (⟨0, 0, 3, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t d0).g)).1, (after2 img t d0).sp, some ((AddSubShift.result true true (⟨0, 0, 3, 0, 1, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after2 img t d0).g)).2), (after2 img t d0).V⟩

def after4 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  (after3 img t d0)

def after5 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  ⟨(after4 img t d0).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨0, 0, 1, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) (after4 img t d0).g (after4 img t d0).sp 0#4)).1, (after4 img t d0).sp, (after4 img t d0).fl, (after4 img t d0).V⟩

def after6 (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap :=
  (⟨((after5 img t d0)).g, ((after5 img t d0)).sp, ((after5 img t d0)).fl, patch ((after5 img t d0)).V (((baseOf ((after5 img t d0)).g ((after5 img t d0)).sp 2 + BitVec.ofInt 64 (0)))) 4 (fun j => (Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 0 (IsaWitness.Release.Export.KitL1.onGpr ((after5 img t d0)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d0 : BitVec 32) : StateSnap := (after6 img t d0)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d0 : BitVec 32)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 4 4)
    (perm0 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 4 d0)
    (guard4 : ∃ fl, (after3 img t d0).fl = some fl ∧ condHolds 0 fl = false)
    (span6 : SpanAt P ((baseOf ((after5 img t d0)).g ((after5 img t d0)).sp 2 + BitVec.ofInt 64 (0))) 4 4)
    (perm6 : WriteNormalOK E s ((baseOf ((after5 img t d0)).g ((after5 img t d0)).sp 2 + BitVec.ofInt 64 (0))) 4) :
    RecordedContractN plan E P 7 (site img 0) (site img 7)
      (atSnap s t) (atSnap s (out img t d0)) := by
  intro u cur snap
  obtain ⟨v3,r3,a3,s3,h3⟩ := after0.body l good det s P t d0 span0 perm0 u cur snap
  obtain ⟨v4,r4,a4,s4,h4⟩ := Loop.latch (P := P) (s := s) (t := (after3 img t d0))
    l good det 4 8 ⟨4, 0⟩ false rfl edge4 a3 s3 guard4.choose_spec.1 guard4.choose_spec.2
  have run4 := r3.append r4
  have log4 := h3.append h4
  clear r3 r4 h3 h4 a3 s3
  have step5 := stepAddGprTimed good det (s₀ := s) (g := (after4 img t d0).g)
    (sp := (after4 img t d0).sp) (fl := (after4 img t d0).fl) (V := (after4 img t d0).V) (⟨0, 0, 1, 1, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v4 a4 s4
  have h5 := Recorded.noData (P := P) r5 det a4 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear step5 run4 r5 log4 h5 a4 s4
  have mem6Timed := stepStrUTimed (good) (det) (s₀ := s)
    (g := ((after5 img t d0)).g) (sp := ((after5 img t d0)).sp) (fl := ((after5 img t d0)).fl) (V := ((after5 img t d0)).V)
    (b := ((baseOf ((after5 img t d0)).g ((after5 img t d0)).sp 2 + BitVec.ofInt 64 (0)))) ⟨0,0,2,0⟩
    ((l).code 6 (by decide)) ((l).code 7 (by decide))
    (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm6).toWriteOK (beq_iff_eq.mpr (span6).aligned)
  have mem6 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after5 img t d0)) (z := (after6 img t d0)) (rn := 2) (ix := none) (wr := true)
    (size := 4) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after5 img t d0)).g ((after5 img t d0)).sp 2 + BitVec.ofInt 64 (0))))
    ((l).planAt 6 (by decide)) (det) ((l).code 6 (by decide))
    (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span6) (perm6) mem6Timed
  obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 v5 a5 s5
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear mem6Timed mem6 run5 r6 log5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path1

end CertiFFI.Card.Tests.TrapNext.Steps.next
end
