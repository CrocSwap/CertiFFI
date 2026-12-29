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
namespace OpenDoor.tree_get
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  tree_getPC : BitVec 64

def image : Image := ⟨0x400940⟩

namespace Steps.tree_get

def ops : Nat → Listing.Op
  | 0 => .orr ⟨1, 0, 0, 0, 31, 3⟩
  | 1 => .orr ⟨1, 0, 2, 0, 31, 0⟩
  | 2 => .cbnz ⟨1, 5, 3⟩
  | 3 => .jump 8
  | 4 => .ldp ⟨1, 0, 3, 3, 4⟩
  | 5 => .csel ⟨1, 4, 9, 3, 3⟩
  | 6 => .cbz ⟨1, 5, 3⟩
  | 7 => .ldrU ⟨1, 2, 3, 4⟩
  | 8 => .subsShift ⟨1, 0, 1, 0, 4, 31⟩
  | 9 => .condBranch ⟨524283, 1⟩
  | 10 => .ldrU ⟨1, 3, 3, 0⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 12
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xaa0003e3, 0xaa0203e0, 0xb50000a3, 0x14000008, 0xa9400c64, 0x9a849063, 0xb40000a3, 0xf9400864, 0xeb01009f, 0x54ffff61, 0xf9400c60, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 4 then 8 else if i = 7 then 8 else if i = 10 then 8 else 1
abbrev site (img : Image) := Layout.pc img.tree_getPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.tree_getPC listing width

def accessPlan := Layout.plan (fun _ => image.tree_getPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.tree_getPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.tree_get

end OpenDoor.tree_get

namespace OpenDoor.tree_get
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

end OpenDoor.tree_get

namespace OpenDoor.tree_get.Steps.tree_get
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 4, 5, 7, 8, 10]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(6, 11, 5#19), (9, 4, 524283#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge6 : Loop.edgeOK listing 6 11 5#19 = true :=
  List.all_eq_true.mp edges_ok (6, 11, 5#19) (by decide)

theorem edge9 : Loop.edgeOK listing 9 4 524283#19 = true :=
  List.all_eq_true.mp edges_ok (9, 4, 524283#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 3⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 3⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after0 img t).g)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  { (after1 img t) with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after2 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard2 : (!cbzIsZero 1 3 (after1 img t).g) = true) :
    RecordedContractN plan E P 3 (site img 0) (site img 7)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepOrrTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 0, 31, 3⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  have step1 := stepOrrTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨1, 0, 2, 0, 31, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear step1 r0 r1 h0 h1 a0 s0
  have eq2 : Table.destination (Layout.pc (img.tree_getPC) listing 2) 5#19 = Layout.pc (img.tree_getPC) listing 7 :=
    bcond_taken_eq (img.tree_getPC) listing.entry 2 7 5 (by decide +kernel)
  have step2 := stepCbnzTimed good det (s₀ := s) (g := (after1 img t).g)
    (sp := (after1 img t).sp) (fl := (after1 img t).fl) (V := (after1 img t).V) ⟨1, 5, 3⟩
    (l.code 2 (by decide)) (l.code 7 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.tree_getPC) listing 2) 5#19).toNat < 2 ^ 55
        rw [eq2]
        have := good.low _ _ (l.code 7 (by decide))
        omega)
    (by dsimp only; rw [guard2]; exact eq2)
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear eq2 step2 run1 r2 log1 h2 a1 s1
  exact ⟨v2,run2,a2,s2,log2⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 3⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 3⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after0 img t).g)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  { (after1 img t) with fl := none }

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  { (after2 img t) with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after3 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard2 : (!cbzIsZero 1 3 (after1 img t).g) = false) :
    RecordedContractN plan E P 4 (site img 0) (site img 11)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepOrrTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 0, 0, 0, 31, 3⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  have step1 := stepOrrTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨1, 0, 2, 0, 31, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear step1 r0 r1 h0 h1 a0 s0
  have eq2 : Table.destination (Layout.pc (img.tree_getPC) listing 2) 5#19 = Layout.pc (img.tree_getPC) listing 7 :=
    bcond_taken_eq (img.tree_getPC) listing.entry 2 7 5 (by decide +kernel)
  have step2 := stepCbnzTimed good det (s₀ := s) (g := (after1 img t).g)
    (sp := (after1 img t).sp) (fl := (after1 img t).fl) (V := (after1 img t).V) ⟨1, 5, 3⟩
    (l.code 2 (by decide)) (l.code 3 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by decide +kernel) rfl
    (by change (Table.destination (Layout.pc (img.tree_getPC) listing 2) 5#19).toNat < 2 ^ 55
        rw [eq2]
        have := good.low _ _ (l.code 7 (by decide))
        omega)
    (by dsimp only; rw [guard2]; simp [Layout.pc, BitVec.add_assoc])
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear eq2 step2 run1 r2 log1 h2 a1 s1
  have eq3 : Table.destination (Layout.pc (img.tree_getPC) listing 3) 8 = Layout.pc (img.tree_getPC) listing 11 :=
    jump_taken_eq (img.tree_getPC) listing.entry 3 11 8 (by decide +kernel)
  obtain ⟨v3,r3,a3,s3,h3⟩ := Recorded.jump (P := P) good det 8
    (l.code 3 (by decide)) (l.code 11 (by decide)) (l.planAt 3 (by decide))
    (word_continues 3 (by decide)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [eq3]; have := good.low _ _ (l.code 11 (by decide)); omega)
    eq3 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear eq3 run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end path1

namespace path2
def after7 (_img : Image) (t : StateSnap) (d7 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d7)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after8 (img : Image) (t : StateSnap) (d7 : BitVec 64) : StateSnap :=
  ⟨(after7 img t d7).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after7 img t d7).g)).1, (after7 img t d7).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after7 img t d7).g)).2), (after7 img t d7).V⟩

def after9 (img : Image) (t : StateSnap) (d7 : BitVec 64) : StateSnap :=
  (after8 img t d7)

def after4 (img : Image) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap :=
  ⟨(((after9 img t d7).g.setIfInBounds 4 lo4).setIfInBounds 3 hi4), (after9 img t d7).sp, (after9 img t d7).fl, (after9 img t d7).V⟩

def after5 (img : Image) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap :=
  ⟨(after4 img t d7 lo4 hi4).g.setIfInBounds (Conditional.Csel.operands (⟨1, 4, 9, 3, 3⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.selectU false false (Conditional.Csel.operands (⟨1, 4, 9, 3, 3⟩)) (snapRegs (site img 5) (after4 img t d7 lo4 hi4).g (after4 img t d7 lo4 hi4).sp ((after4 img t d7 lo4 hi4).fl.getD 0#4))), (after4 img t d7 lo4 hi4).sp, some ((after4 img t d7 lo4 hi4).fl.getD 0#4), (after4 img t d7 lo4 hi4).V⟩

def after6 (img : Image) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap :=
  { (after5 img t d7 lo4 hi4) with fl := none }

def out (img : Image) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap := (after6 img t d7 lo4 hi4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64)
    (span7 : SpanAt P ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16))) 8 8)
    (perm7 : ReadOK s t.V ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16))) 8 d7)
    (guard9 : ∃ fl, (after8 img t d7).fl = some fl ∧ condHolds 1 fl = true)
    (span4 : SpanAt P ((baseOf (after9 img t d7).g (after9 img t d7).sp 3) + BitVec.ofInt 64 (0)) 16 8)
    (perm4 : ReadOK s (after9 img t d7).V ((baseOf (after9 img t d7).g (after9 img t d7).sp 3) + BitVec.ofInt 64 (0)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo4 hi4))
    (guard6 : cbzIsZero 1 3 (after5 img t d7 lo4 hi4).g = true) :
    RecordedContractN plan E P 6 (site img 7) (site img 11)
      (atSnap s t) (atSnap s (out img t d7 lo4 hi4)) := by
  intro u cur snap
  have mem7Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16)))) ⟨1,2,3,4⟩ (d7)
    ((l).code 7 (by decide)) ((l).code 8 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm7) (beq_iff_eq.mpr (span7).aligned)
  have mem7 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after7 img t d7)) (rn := 3) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (16)) (b := ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16))))
    ((l).planAt 7 (by decide)) (det) ((l).code 7 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span7) ⟨rfl,(d7),(perm7)⟩ mem7Timed
  obtain ⟨v7,r7,a7,s7,h7⟩ := mem7 u cur snap
  clear mem7Timed mem7
  have step8 := stepSubsShiftTimed good det (s₀ := s) (g := (after7 img t d7).g)
    (sp := (after7 img t d7).sp) (fl := (after7 img t d7).fl) (V := (after7 img t d7).V) (⟨1, 0, 1, 0, 4, 31⟩) (l.code 8 (by decide)) (l.code 9 (by decide)) (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v8,_,r8,a8,s8⟩ := step8 v7 a7 s7
  have h8 := Recorded.noData (P := P) r8 det a7 (op := listing.op 8)
    (l.code 8 (by decide)) (l.planAt 8 (by decide))
    (word_continues 8 (by decide)).ne (word_noRaise 8 (by decide)) rfl
  have run8 := r7.append r8
  have log8 := h7.append h8
  clear step8 r7 r8 h7 h8 a7 s7
  obtain ⟨v9,r9,a9,s9,h9⟩ := Loop.latch (P := P) (s := s) (t := (after8 img t d7))
    l good det 9 4 ⟨524283, 1⟩ true rfl edge9 a8 s8 guard9.choose_spec.1 guard9.choose_spec.2
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear run8 r9 log8 h9 a8 s8
  have mem4Timed := stepLdpXTimed good det (s₀ := s) (g := (after9 img t d7).g) (sp := (after9 img t d7).sp) (fl := (after9 img t d7).fl) (V := (after9 img t d7).V) (b := ((baseOf (after9 img t d7).g (after9 img t d7).sp 3) + BitVec.ofInt 64 (0))) (lo := lo4) (hi := hi4)
    ⟨1, 0, 3, 3, 4⟩ (l.code 4 (by decide)) (l.code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl (fun h => absurd h (by decide)) perm4
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after9 img t d7)) (z := (after4 img t d7 lo4 hi4)) (rn := 3) (ix := none) (wr := false)
    (size := 16) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (after9 img t d7).g (after9 img t d7).sp 3) + BitVec.ofInt 64 (0)))
    (l.planAt 4 (by decide)) det (l.code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    rfl (fun h => absurd h (by decide)) (by decide) span4 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo4 hi4),perm4⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 v9 a9 s9
  have run4 := run9.append r4
  have log4 := log9.append h4
  clear mem4Timed mem4 run9 r4 log9 h4 a9 s9
  have step5 := stepCselTimed good det (s₀ := s) (g := (after4 img t d7 lo4 hi4).g)
    (sp := (after4 img t d7 lo4 hi4).sp) (fl := ((after4 img t d7 lo4 hi4).fl.getD 0#4)) (V := (after4 img t d7 lo4 hi4).V) (⟨1, 4, 9, 3, 3⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v4 a4 s4
  have h5 := Recorded.noData (P := P) r5 det a4 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear step5 run4 r5 log4 h5 a4 s4
  obtain ⟨v6,r6,a6,s6,h6⟩ := Loop.guardStep (P := P) (s := s) (t := (after5 img t d7 lo4 hi4))
    l good det 6 11 ⟨1, 5, 3⟩ true rfl edge6 a5 s5 guard6
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear run5 r6 log5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path2

namespace path3
def after7 (_img : Image) (t : StateSnap) (d7 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d7)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after8 (img : Image) (t : StateSnap) (d7 : BitVec 64) : StateSnap :=
  ⟨(after7 img t d7).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after7 img t d7).g)).1, (after7 img t d7).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after7 img t d7).g)).2), (after7 img t d7).V⟩

def after9 (img : Image) (t : StateSnap) (d7 : BitVec 64) : StateSnap :=
  (after8 img t d7)

def after4 (img : Image) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap :=
  ⟨(((after9 img t d7).g.setIfInBounds 4 lo4).setIfInBounds 3 hi4), (after9 img t d7).sp, (after9 img t d7).fl, (after9 img t d7).V⟩

def after5 (img : Image) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap :=
  ⟨(after4 img t d7 lo4 hi4).g.setIfInBounds (Conditional.Csel.operands (⟨1, 4, 9, 3, 3⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.selectU false false (Conditional.Csel.operands (⟨1, 4, 9, 3, 3⟩)) (snapRegs (site img 5) (after4 img t d7 lo4 hi4).g (after4 img t d7 lo4 hi4).sp ((after4 img t d7 lo4 hi4).fl.getD 0#4))), (after4 img t d7 lo4 hi4).sp, some ((after4 img t d7 lo4 hi4).fl.getD 0#4), (after4 img t d7 lo4 hi4).V⟩

def after6 (img : Image) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap :=
  { (after5 img t d7 lo4 hi4) with fl := none }

def out (img : Image) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64) : StateSnap := (after6 img t d7 lo4 hi4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d7 : BitVec 64) (lo4 : BitVec 64) (hi4 : BitVec 64)
    (span7 : SpanAt P ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16))) 8 8)
    (perm7 : ReadOK s t.V ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16))) 8 d7)
    (guard9 : ∃ fl, (after8 img t d7).fl = some fl ∧ condHolds 1 fl = true)
    (span4 : SpanAt P ((baseOf (after9 img t d7).g (after9 img t d7).sp 3) + BitVec.ofInt 64 (0)) 16 8)
    (perm4 : ReadOK s (after9 img t d7).V ((baseOf (after9 img t d7).g (after9 img t d7).sp 3) + BitVec.ofInt 64 (0)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo4 hi4))
    (guard6 : cbzIsZero 1 3 (after5 img t d7 lo4 hi4).g = false) :
    RecordedContractN plan E P 6 (site img 7) (site img 7)
      (atSnap s t) (atSnap s (out img t d7 lo4 hi4)) := by
  intro u cur snap
  have mem7Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16)))) ⟨1,2,3,4⟩ (d7)
    ((l).code 7 (by decide)) ((l).code 8 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm7) (beq_iff_eq.mpr (span7).aligned)
  have mem7 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after7 img t d7)) (rn := 3) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (16)) (b := ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16))))
    ((l).planAt 7 (by decide)) (det) ((l).code 7 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span7) ⟨rfl,(d7),(perm7)⟩ mem7Timed
  obtain ⟨v7,r7,a7,s7,h7⟩ := mem7 u cur snap
  clear mem7Timed mem7
  have step8 := stepSubsShiftTimed good det (s₀ := s) (g := (after7 img t d7).g)
    (sp := (after7 img t d7).sp) (fl := (after7 img t d7).fl) (V := (after7 img t d7).V) (⟨1, 0, 1, 0, 4, 31⟩) (l.code 8 (by decide)) (l.code 9 (by decide)) (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v8,_,r8,a8,s8⟩ := step8 v7 a7 s7
  have h8 := Recorded.noData (P := P) r8 det a7 (op := listing.op 8)
    (l.code 8 (by decide)) (l.planAt 8 (by decide))
    (word_continues 8 (by decide)).ne (word_noRaise 8 (by decide)) rfl
  have run8 := r7.append r8
  have log8 := h7.append h8
  clear step8 r7 r8 h7 h8 a7 s7
  obtain ⟨v9,r9,a9,s9,h9⟩ := Loop.latch (P := P) (s := s) (t := (after8 img t d7))
    l good det 9 4 ⟨524283, 1⟩ true rfl edge9 a8 s8 guard9.choose_spec.1 guard9.choose_spec.2
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear run8 r9 log8 h9 a8 s8
  have mem4Timed := stepLdpXTimed good det (s₀ := s) (g := (after9 img t d7).g) (sp := (after9 img t d7).sp) (fl := (after9 img t d7).fl) (V := (after9 img t d7).V) (b := ((baseOf (after9 img t d7).g (after9 img t d7).sp 3) + BitVec.ofInt 64 (0))) (lo := lo4) (hi := hi4)
    ⟨1, 0, 3, 3, 4⟩ (l.code 4 (by decide)) (l.code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl (fun h => absurd h (by decide)) perm4
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after9 img t d7)) (z := (after4 img t d7 lo4 hi4)) (rn := 3) (ix := none) (wr := false)
    (size := 16) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (after9 img t d7).g (after9 img t d7).sp 3) + BitVec.ofInt 64 (0)))
    (l.planAt 4 (by decide)) det (l.code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    rfl (fun h => absurd h (by decide)) (by decide) span4 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo4 hi4),perm4⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 v9 a9 s9
  have run4 := run9.append r4
  have log4 := log9.append h4
  clear mem4Timed mem4 run9 r4 log9 h4 a9 s9
  have step5 := stepCselTimed good det (s₀ := s) (g := (after4 img t d7 lo4 hi4).g)
    (sp := (after4 img t d7 lo4 hi4).sp) (fl := ((after4 img t d7 lo4 hi4).fl.getD 0#4)) (V := (after4 img t d7 lo4 hi4).V) (⟨1, 4, 9, 3, 3⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v4 a4 s4
  have h5 := Recorded.noData (P := P) r5 det a4 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear step5 run4 r5 log4 h5 a4 s4
  obtain ⟨v6,r6,a6,s6,h6⟩ := Loop.guardStep (P := P) (s := s) (t := (after5 img t d7 lo4 hi4))
    l good det 6 11 ⟨1, 5, 3⟩ false rfl edge6 a5 s5 guard6
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear run5 r6 log5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path3

namespace path4
def after7 (_img : Image) (t : StateSnap) (d7 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d7)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after8 (img : Image) (t : StateSnap) (d7 : BitVec 64) : StateSnap :=
  ⟨(after7 img t d7).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after7 img t d7).g)).1, (after7 img t d7).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 4, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after7 img t d7).g)).2), (after7 img t d7).V⟩

def after9 (img : Image) (t : StateSnap) (d7 : BitVec 64) : StateSnap :=
  (after8 img t d7)

def after10 (img : Image) (t : StateSnap) (d7 : BitVec 64) (d10 : BitVec 64) : StateSnap :=
  (⟨(((after9 img t d7)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d10)))), ((after9 img t d7)).sp, ((after9 img t d7)).fl, ((after9 img t d7)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d7 : BitVec 64) (d10 : BitVec 64) : StateSnap := (after10 img t d7 d10)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d7 : BitVec 64) (d10 : BitVec 64)
    (span7 : SpanAt P ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16))) 8 8)
    (perm7 : ReadOK s t.V ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16))) 8 d7)
    (guard9 : ∃ fl, (after8 img t d7).fl = some fl ∧ condHolds 1 fl = false)
    (span10 : SpanAt P ((baseOf ((after9 img t d7)).g ((after9 img t d7)).sp 3 + BitVec.ofInt 64 (24))) 8 8)
    (perm10 : ReadOK s (after9 img t d7).V ((baseOf ((after9 img t d7)).g ((after9 img t d7)).sp 3 + BitVec.ofInt 64 (24))) 8 d10) :
    RecordedContractN plan E P 4 (site img 7) (site img 11)
      (atSnap s t) (atSnap s (out img t d7 d10)) := by
  intro u cur snap
  have mem7Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16)))) ⟨1,2,3,4⟩ (d7)
    ((l).code 7 (by decide)) ((l).code 8 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm7) (beq_iff_eq.mpr (span7).aligned)
  have mem7 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after7 img t d7)) (rn := 3) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (16)) (b := ((baseOf (t).g (t).sp 3 + BitVec.ofInt 64 (16))))
    ((l).planAt 7 (by decide)) (det) ((l).code 7 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span7) ⟨rfl,(d7),(perm7)⟩ mem7Timed
  obtain ⟨v7,r7,a7,s7,h7⟩ := mem7 u cur snap
  clear mem7Timed mem7
  have step8 := stepSubsShiftTimed good det (s₀ := s) (g := (after7 img t d7).g)
    (sp := (after7 img t d7).sp) (fl := (after7 img t d7).fl) (V := (after7 img t d7).V) (⟨1, 0, 1, 0, 4, 31⟩) (l.code 8 (by decide)) (l.code 9 (by decide)) (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v8,_,r8,a8,s8⟩ := step8 v7 a7 s7
  have h8 := Recorded.noData (P := P) r8 det a7 (op := listing.op 8)
    (l.code 8 (by decide)) (l.planAt 8 (by decide))
    (word_continues 8 (by decide)).ne (word_noRaise 8 (by decide)) rfl
  have run8 := r7.append r8
  have log8 := h7.append h8
  clear step8 r7 r8 h7 h8 a7 s7
  obtain ⟨v9,r9,a9,s9,h9⟩ := Loop.latch (P := P) (s := s) (t := (after8 img t d7))
    l good det 9 4 ⟨524283, 1⟩ false rfl edge9 a8 s8 guard9.choose_spec.1 guard9.choose_spec.2
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear run8 r9 log8 h9 a8 s8
  have mem10Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after9 img t d7)).g) (sp := ((after9 img t d7)).sp) (fl := ((after9 img t d7)).fl) (V := ((after9 img t d7)).V)
    (b := ((baseOf ((after9 img t d7)).g ((after9 img t d7)).sp 3 + BitVec.ofInt 64 (24)))) ⟨1,3,3,0⟩ (d10)
    ((l).code 10 (by decide)) ((l).code 11 (by decide))
    (word_continues 10 (by decide)) (word_noRaise 10 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm10) (beq_iff_eq.mpr (span10).aligned)
  have mem10 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after9 img t d7)) (z := (after10 img t d7 d10)) (rn := 3) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (24)) (b := ((baseOf ((after9 img t d7)).g ((after9 img t d7)).sp 3 + BitVec.ofInt 64 (24))))
    ((l).planAt 10 (by decide)) (det) ((l).code 10 (by decide))
    (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span10) ⟨rfl,(d10),(perm10)⟩ mem10Timed
  obtain ⟨v10,r10,a10,s10,h10⟩ := mem10 v9 a9 s9
  have run10 := run9.append r10
  have log10 := log9.append h10
  clear mem10Timed mem10 run9 r10 log9 h10 a9 s9
  exact ⟨v10,run10,a10,s10,log10⟩

end path4

end OpenDoor.tree_get.Steps.tree_get
end
