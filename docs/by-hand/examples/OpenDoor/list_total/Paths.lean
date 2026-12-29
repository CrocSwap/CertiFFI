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
public import CertiFFI.Card.Walk.OpStepNop
public import CertiFFI.Card.Walk.OpStepBranch

@[expose] public noncomputable section
namespace OpenDoor.list_total
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  list_totalPC : BitVec 64

def image : Image := ⟨0x4008b0⟩

namespace Steps.list_total

def ops : Nat → Listing.Op
  | 0 => .orr ⟨1, 0, 0, 0, 31, 1⟩
  | 1 => .movz ⟨1, 0, 0, 0⟩
  | 2 => .cbz ⟨1, 6, 1⟩
  | 3 => .nop
  | 4 => .ldrU ⟨0, 4, 1, 2⟩
  | 5 => .ldrU ⟨1, 0, 1, 1⟩
  | 6 => .addShift ⟨1, 0, 2, 0, 0, 0⟩
  | 7 => .cbnz ⟨1, 524285, 1⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 9
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xaa0003e1, 0xd2800000, 0xb40000c1, 0xd503201f, 0xb9401022, 0xf9400021, 0x8b020000, 0xb5ffffa1, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 4 then 4 else if i = 5 then 8 else 1
abbrev site (img : Image) := Layout.pc img.list_totalPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.list_totalPC listing width

def accessPlan := Layout.plan (fun _ => image.list_totalPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.list_totalPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.list_total

end OpenDoor.list_total

namespace OpenDoor.list_total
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

end OpenDoor.list_total

namespace OpenDoor.list_total.Steps.list_total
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


abbrev checkedWords : List Nat := [0, 1, 4, 5, 6, 7]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(2, 8, 6#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge2 : Loop.edgeOK listing 2 8 6#19 = true :=
  List.all_eq_true.mp edges_ok (2, 8, 6#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after0 img t).g), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  { (after1 img t) with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after2 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard2 : cbzIsZero 1 1 (after1 img t).g = true) :
    RecordedContractN plan E P 3 (site img 0) (site img 8)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepOrrTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 0, 31, 1⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  obtain ⟨v2,r2,a2,s2,h2⟩ := Loop.guardStep (P := P) (s := s) (t := (after1 img t))
    l good det 2 8 ⟨1, 6, 1⟩ true rfl edge2 a1 s1 guard2
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear run1 r2 log1 h2 a1 s1
  exact ⟨v2,run2,a2,s2,log2⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after0 img t).g), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  { (after1 img t) with fl := none }

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  (after2 img t)

def out (img : Image) (t : StateSnap) : StateSnap := (after3 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard2 : cbzIsZero 1 1 (after1 img t).g = false) :
    RecordedContractN plan E P 4 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepOrrTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 0, 31, 1⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  obtain ⟨v2,r2,a2,s2,h2⟩ := Loop.guardStep (P := P) (s := s) (t := (after1 img t))
    l good det 2 8 ⟨1, 6, 1⟩ false rfl edge2 a1 s1 guard2
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear run1 r2 log1 h2 a1 s1
  have step3 := stepNopTimed good det (s₀ := s) (g := (after2 img t).g)
    (sp := (after2 img t).sp) (fl := (after2 img t).fl) (V := (after2 img t).V) (l.code 3 (by decide)) (l.code 4 (by decide)) (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel)
  obtain ⟨v3,_,r3,a3,s3⟩ := step3 v2 a2 s2
  have h3 := Recorded.nop (P := P) r3 det a2
    (l.code 3 (by decide)) (l.planAt 3 (by decide))
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear step3 run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end path1

namespace path2
def after4 (_img : Image) (t : StateSnap) (d4 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d4)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64) : StateSnap :=
  (⟨(((after4 img t d4)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d5)))), ((after4 img t d4)).sp, ((after4 img t d4)).fl, ((after4 img t d4)).V⟩ : StateSnap)

def after6 (img : Image) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64) : StateSnap :=
  ⟨(after5 img t d4 d5).g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 2, 0, 0, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d4 d5).g)).1, (after5 img t d4 d5).sp, (after5 img t d4 d5).fl, (after5 img t d4 d5).V⟩

def after7 (img : Image) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64) : StateSnap :=
  { (after6 img t d4 d5) with fl := none }

def out (img : Image) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64) : StateSnap := (after7 img t d4 d5)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64)
    (span4 : SpanAt P ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (16))) 4 4)
    (perm4 : ReadOK s t.V ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (16))) 4 d4)
    (span5 : SpanAt P ((baseOf ((after4 img t d4)).g ((after4 img t d4)).sp 1 + BitVec.ofInt 64 (0))) 8 8)
    (perm5 : ReadOK s (after4 img t d4).V ((baseOf ((after4 img t d4)).g ((after4 img t d4)).sp 1 + BitVec.ofInt 64 (0))) 8 d5)
    (guard7 : (!cbzIsZero 1 1 (after6 img t d4 d5).g) = true) :
    RecordedContractN plan E P 4 (site img 4) (site img 4)
      (atSnap s t) (atSnap s (out img t d4 d5)) := by
  intro u cur snap
  have mem4Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (16)))) ⟨0,4,1,2⟩ (d4)
    ((l).code 4 (by decide)) ((l).code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm4) (beq_iff_eq.mpr (span4).aligned)
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after4 img t d4)) (rn := 1) (ix := none) (wr := false)
    (size := 4) (off := BitVec.ofInt 64 (16)) (b := ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (16))))
    ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
  clear mem4Timed mem4
  have mem5Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after4 img t d4)).g) (sp := ((after4 img t d4)).sp) (fl := ((after4 img t d4)).fl) (V := ((after4 img t d4)).V)
    (b := ((baseOf ((after4 img t d4)).g ((after4 img t d4)).sp 1 + BitVec.ofInt 64 (0)))) ⟨1,0,1,1⟩ (d5)
    ((l).code 5 (by decide)) ((l).code 6 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm5) (beq_iff_eq.mpr (span5).aligned)
  have mem5 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after4 img t d4)) (z := (after5 img t d4 d5)) (rn := 1) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after4 img t d4)).g ((after4 img t d4)).sp 1 + BitVec.ofInt 64 (0))))
    ((l).planAt 5 (by decide)) (det) ((l).code 5 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span5) ⟨rfl,(d5),(perm5)⟩ mem5Timed
  obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 v4 a4 s4
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear mem5Timed mem5 r4 r5 h4 h5 a4 s4
  have step6 := stepAddShiftTimed good det (s₀ := s) (g := (after5 img t d4 d5).g)
    (sp := (after5 img t d4 d5).sp) (fl := (after5 img t d4 d5).fl) (V := (after5 img t d4 d5).V) (⟨1, 0, 2, 0, 0, 0⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v6,_,r6,a6,s6⟩ := step6 v5 a5 s5
  have h6 := Recorded.noData (P := P) r6 det a5 (op := listing.op 6)
    (l.code 6 (by decide)) (l.planAt 6 (by decide))
    (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear step6 run5 r6 log5 h6 a5 s5
  have eq7 : Table.destination (Layout.pc (img.list_totalPC) listing 7) 524285#19 = Layout.pc (img.list_totalPC) listing 4 :=
    bcond_taken_eq (img.list_totalPC) listing.entry 7 4 524285 (by decide +kernel)
  have step7 := stepCbnzTimed good det (s₀ := s) (g := (after6 img t d4 d5).g)
    (sp := (after6 img t d4 d5).sp) (fl := (after6 img t d4 d5).fl) (V := (after6 img t d4 d5).V) ⟨1, 524285, 1⟩
    (l.code 7 (by decide)) (l.code 4 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.list_totalPC) listing 7) 524285#19).toNat < 2 ^ 55
        rw [eq7]
        have := good.low _ _ (l.code 4 (by decide))
        omega)
    (by dsimp only; rw [guard7]; exact eq7)
  obtain ⟨v7,_,r7,a7,s7⟩ := step7 v6 a6 s6
  have h7 := Recorded.noData (P := P) r7 det a6 (op := listing.op 7)
    (l.code 7 (by decide)) (l.planAt 7 (by decide))
    (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear eq7 step7 run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path2

namespace path3
def after4 (_img : Image) (t : StateSnap) (d4 : BitVec 32) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d4)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64) : StateSnap :=
  (⟨(((after4 img t d4)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d5)))), ((after4 img t d4)).sp, ((after4 img t d4)).fl, ((after4 img t d4)).V⟩ : StateSnap)

def after6 (img : Image) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64) : StateSnap :=
  ⟨(after5 img t d4 d5).g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 2, 0, 0, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after5 img t d4 d5).g)).1, (after5 img t d4 d5).sp, (after5 img t d4 d5).fl, (after5 img t d4 d5).V⟩

def after7 (img : Image) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64) : StateSnap :=
  { (after6 img t d4 d5) with fl := none }

def out (img : Image) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64) : StateSnap := (after7 img t d4 d5)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d4 : BitVec 32) (d5 : BitVec 64)
    (span4 : SpanAt P ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (16))) 4 4)
    (perm4 : ReadOK s t.V ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (16))) 4 d4)
    (span5 : SpanAt P ((baseOf ((after4 img t d4)).g ((after4 img t d4)).sp 1 + BitVec.ofInt 64 (0))) 8 8)
    (perm5 : ReadOK s (after4 img t d4).V ((baseOf ((after4 img t d4)).g ((after4 img t d4)).sp 1 + BitVec.ofInt 64 (0))) 8 d5)
    (guard7 : (!cbzIsZero 1 1 (after6 img t d4 d5).g) = false) :
    RecordedContractN plan E P 4 (site img 4) (site img 8)
      (atSnap s t) (atSnap s (out img t d4 d5)) := by
  intro u cur snap
  have mem4Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (16)))) ⟨0,4,1,2⟩ (d4)
    ((l).code 4 (by decide)) ((l).code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm4) (beq_iff_eq.mpr (span4).aligned)
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after4 img t d4)) (rn := 1) (ix := none) (wr := false)
    (size := 4) (off := BitVec.ofInt 64 (16)) (b := ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (16))))
    ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
  clear mem4Timed mem4
  have mem5Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after4 img t d4)).g) (sp := ((after4 img t d4)).sp) (fl := ((after4 img t d4)).fl) (V := ((after4 img t d4)).V)
    (b := ((baseOf ((after4 img t d4)).g ((after4 img t d4)).sp 1 + BitVec.ofInt 64 (0)))) ⟨1,0,1,1⟩ (d5)
    ((l).code 5 (by decide)) ((l).code 6 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm5) (beq_iff_eq.mpr (span5).aligned)
  have mem5 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after4 img t d4)) (z := (after5 img t d4 d5)) (rn := 1) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after4 img t d4)).g ((after4 img t d4)).sp 1 + BitVec.ofInt 64 (0))))
    ((l).planAt 5 (by decide)) (det) ((l).code 5 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span5) ⟨rfl,(d5),(perm5)⟩ mem5Timed
  obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 v4 a4 s4
  have run5 := r4.append r5
  have log5 := h4.append h5
  clear mem5Timed mem5 r4 r5 h4 h5 a4 s4
  have step6 := stepAddShiftTimed good det (s₀ := s) (g := (after5 img t d4 d5).g)
    (sp := (after5 img t d4 d5).sp) (fl := (after5 img t d4 d5).fl) (V := (after5 img t d4 d5).V) (⟨1, 0, 2, 0, 0, 0⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v6,_,r6,a6,s6⟩ := step6 v5 a5 s5
  have h6 := Recorded.noData (P := P) r6 det a5 (op := listing.op 6)
    (l.code 6 (by decide)) (l.planAt 6 (by decide))
    (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear step6 run5 r6 log5 h6 a5 s5
  have eq7 : Table.destination (Layout.pc (img.list_totalPC) listing 7) 524285#19 = Layout.pc (img.list_totalPC) listing 4 :=
    bcond_taken_eq (img.list_totalPC) listing.entry 7 4 524285 (by decide +kernel)
  have step7 := stepCbnzTimed good det (s₀ := s) (g := (after6 img t d4 d5).g)
    (sp := (after6 img t d4 d5).sp) (fl := (after6 img t d4 d5).fl) (V := (after6 img t d4 d5).V) ⟨1, 524285, 1⟩
    (l.code 7 (by decide)) (l.code 8 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.list_totalPC) listing 7) 524285#19).toNat < 2 ^ 55
        rw [eq7]
        have := good.low _ _ (l.code 4 (by decide))
        omega)
    (by dsimp only; rw [guard7]; simp [Layout.pc, BitVec.add_assoc])
  obtain ⟨v7,_,r7,a7,s7⟩ := step7 v6 a6 s6
  have h7 := Recorded.noData (P := P) r7 det a6 (op := listing.op 7)
    (l.code 7 (by decide)) (l.planAt 7 (by decide))
    (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear eq7 step7 run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path3

end OpenDoor.list_total.Steps.list_total
end
