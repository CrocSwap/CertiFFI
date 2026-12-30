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
namespace CertiFFI.Card.Tests.Forget
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  forgetPC : BitVec 64

def image : Image := ⟨0x400af0⟩

namespace Steps.forget

def ops : Nat → Listing.Op
  | 0 => .ldrU ⟨1, 0, 0, 2⟩
  | 1 => .cbz ⟨1, 19, 2⟩
  | 2 => .orr ⟨1, 0, 0, 0, 31, 4⟩
  | 3 => .jump 2
  | 4 => .cbz ⟨1, 16, 2⟩
  | 5 => .orr ⟨1, 0, 2, 0, 31, 0⟩
  | 6 => .ldp ⟨1, 1, 3, 2, 2⟩
  | 7 => .subsShift ⟨1, 0, 1, 0, 3, 31⟩
  | 8 => .condBranch ⟨524284, 1⟩
  | 9 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 10 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 11 => .ldrU ⟨1, 0, 0, 1⟩
  | 12 => .cbz ⟨1, 10, 1⟩
  | 13 => .strU ⟨1, 1, 1, 2⟩
  | 14 => .cbz ⟨1, 10, 2⟩
  | 15 => .strU ⟨1, 0, 2, 1⟩
  | 16 => .bl 6808
  | 17 => .movz ⟨0, 0, 1, 0⟩
  | 18 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | 19 => .ret ⟨30⟩
  | 20 => .movz ⟨0, 0, 0, 0⟩
  | 21 => .ret ⟨30⟩
  | 22 => .strU ⟨1, 0, 4, 2⟩
  | 23 => .cbnz ⟨1, 524280, 2⟩
  | 24 => .strU ⟨1, 1, 4, 1⟩
  | 25 => .bl 6799
  | 26 => .movz ⟨0, 0, 1, 0⟩
  | 27 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 29
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xf9400002, 0xb4000262, 0xaa0003e4, 0x14000002, 0xb4000202, 0xaa0203e0, 0xa9408c42, 0xeb01007f, 0x54ffff81, 0xa9bf7bfd, 0x910003fd, 0xf9400001, 0xb4000141, 0xf9000422, 0xb4000142, 0xf9000041, 0x94001a98, 0x52800020, 0xa8c17bfd, 0xd65f03c0, 0x52800000, 0xd65f03c0, 0xf9000082, 0xb5ffff02, 0xf9000481, 0x94001a8f, 0x52800020, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 8 else if i = 6 then 8 else if i = 9 then 16 else if i = 11 then 8 else if i = 13 then 8 else if i = 15 then 8 else if i = 18 then 8 else if i = 22 then 8 else if i = 24 then 8 else if i = 27 then 8 else 1
abbrev site (img : Image) := Layout.pc img.forgetPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.forgetPC listing width

def accessPlan := Layout.plan (fun _ => image.forgetPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.forgetPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.forget

end CertiFFI.Card.Tests.Forget

namespace CertiFFI.Card.Tests.Forget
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

end CertiFFI.Card.Tests.Forget

namespace CertiFFI.Card.Tests.Forget.Steps.forget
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


abbrev checkedWords : List Nat := [0, 2, 3, 5, 6, 7, 9, 10, 11, 13, 15, 17, 18, 20, 22, 23, 24, 26, 27]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(1, 20, 19#19), (4, 20, 16#19), (8, 4, 524284#19), (12, 22, 10#19), (14, 24, 10#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge1 : Loop.edgeOK listing 1 20 19#19 = true :=
  List.all_eq_true.mp edges_ok (1, 20, 19#19) (by decide)

theorem edge4 : Loop.edgeOK listing 4 20 16#19 = true :=
  List.all_eq_true.mp edges_ok (4, 20, 16#19) (by decide)

theorem edge8 : Loop.edgeOK listing 8 4 524284#19 = true :=
  List.all_eq_true.mp edges_ok (8, 4, 524284#19) (by decide)

theorem edge12 : Loop.edgeOK listing 12 22 10#19 = true :=
  List.all_eq_true.mp edges_ok (12, 22, 10#19) (by decide)

theorem edge14 : Loop.edgeOK listing 14 24 10#19 = true :=
  List.all_eq_true.mp edges_ok (14, 24, 10#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d0)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after1 (img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap :=
  { (after0 img t d0) with fl := none }

def after20 (img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap :=
  ⟨(after1 img t d0).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) (after1 img t d0).g), (after1 img t d0).sp, (after1 img t d0).fl, (after1 img t d0).V⟩

def out (img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap := (after20 img t d0)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d0 : BitVec 64)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm0 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 8 d0)
    (guard1 : cbzIsZero 1 2 (after0 img t d0).g = true) :
    RecordedContractN plan E P 3 (site img 0) (site img 21)
      (atSnap s t) (atSnap s (out img t d0)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (span0 : SpanAt P ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 8)
      (perm0 : ReadOK s a.V ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 d0) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d0)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem0Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,2⟩ (d0)
      ((l).code 0 (by decide)) ((l).code 1 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm0) (beq_iff_eq.mpr (span0).aligned)
    have mem0 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d0)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 0) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))))
      ((l).planAt 0 (by decide)) (det) ((l).code 0 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span0) ⟨rfl,(d0),(perm0)⟩ mem0Timed
    obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t span0 perm0 u cur snap
  clear part0
  have part1 (a : StateSnap)
      (guard1 : cbzIsZero 1 2 a.g = true) :
      RecordedContractN plan E P 1 (site img 1) (site img 20)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v1,r1,a1,s1,h1⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 1 20 ⟨1, 19, 2⟩ true rfl edge1 cur snap guard1
    exact ⟨v1,r1,a1,s1,h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t d0) guard1 v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  have part20 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 20) (site img 21)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step20 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 0, 0⟩) (l.code 20 (by decide)) (l.code 21 (by decide)) (word_continues 20 (by decide)) (word_noRaise 20 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v20,_,r20,a20,s20⟩ := step20 u cur snap
    have h20 := Recorded.noData (P := P) r20 det cur (op := listing.op 20)
      (l.code 20 (by decide)) (l.planAt 20 (by decide))
      (word_continues 20 (by decide)).ne (word_noRaise 20 (by decide)) rfl
    exact ⟨v20,r20,a20,(by dsimp only [atSnap]; exact s20),h20⟩
  obtain ⟨v20,r20,a20,s20,h20⟩ := part20 (after1 img t d0) v1 a1 s1
  have run20 := run1.append r20
  have log20 := log1.append h20
  clear part20 run1 r20 log1 h20 a1 s1
  exact ⟨v20,run20,a20,s20,log20⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d0)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after1 (img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap :=
  { (after0 img t d0) with fl := none }

def after2 (img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap :=
  ⟨(after1 img t d0).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 4⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 4⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after1 img t d0).g)).1, (after1 img t d0).sp, (after1 img t d0).fl, (after1 img t d0).V⟩

def after3 (img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap :=
  { (after2 img t d0) with fl := none }

def out (img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap := (after3 img t d0)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d0 : BitVec 64)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm0 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 8 d0)
    (guard1 : cbzIsZero 1 2 (after0 img t d0).g = false) :
    RecordedContractN plan E P 4 (site img 0) (site img 5)
      (atSnap s t) (atSnap s (out img t d0)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (span0 : SpanAt P ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 8)
      (perm0 : ReadOK s a.V ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 d0) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d0)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem0Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,2⟩ (d0)
      ((l).code 0 (by decide)) ((l).code 1 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm0) (beq_iff_eq.mpr (span0).aligned)
    have mem0 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d0)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 0) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))))
      ((l).planAt 0 (by decide)) (det) ((l).code 0 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span0) ⟨rfl,(d0),(perm0)⟩ mem0Timed
    obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t span0 perm0 u cur snap
  clear part0
  have part1 (a : StateSnap)
      (guard1 : cbzIsZero 1 2 a.g = false) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v1,r1,a1,s1,h1⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 1 20 ⟨1, 19, 2⟩ false rfl edge1 cur snap guard1
    exact ⟨v1,r1,a1,s1,h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t d0) guard1 v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  have part2 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 2) (site img 3)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 4⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 4⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step2 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 4⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v2,_,r2,a2,s2⟩ := step2 u cur snap
    have h2 := Recorded.noData (P := P) r2 det cur (op := listing.op 2)
      (l.code 2 (by decide)) (l.planAt 2 (by decide))
      (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
    exact ⟨v2,r2,a2,(by dsimp only [atSnap]; exact s2),h2⟩
  obtain ⟨v2,r2,a2,s2,h2⟩ := part2 (after1 img t d0) v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear part2 run1 r2 log1 h2 a1 s1
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 5)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq3 : Table.destination (Layout.pc (img.forgetPC) listing 3) 2 = Layout.pc (img.forgetPC) listing 5 :=
      jump_taken_eq (img.forgetPC) listing.entry 3 5 2 (by decide +kernel)
    obtain ⟨v3,r3,a3,s3,h3⟩ := Recorded.jump (P := P) good det 2
      (l.code 3 (by decide)) (l.code 5 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by rw [eq3]; have := good.low _ _ (l.code 5 (by decide)); omega)
      eq3 cur snap
    exact ⟨v3,r3,a3,s3,h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after2 img t d0) v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear part3 run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end path1

namespace path2
def after5 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after6 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(((after5 img t).g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after6 img t lo6 hi6).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).1, (after6 img t lo6 hi6).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).2), (after6 img t lo6 hi6).V⟩

def after8 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  (after7 img t lo6 hi6)

def after4 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  { (after8 img t lo6 hi6) with fl := none }

def after20 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after4 img t lo6 hi6).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) (after4 img t lo6 hi6).g), (after4 img t lo6 hi6).sp, (after4 img t lo6 hi6).fl, (after4 img t lo6 hi6).V⟩

def out (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap := (after20 img t lo6 hi6)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64)
    (span6 : SpanAt P ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 8)
    (perm6 : ReadOK s (after5 img t).V ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6))
    (guard8 : ∃ fl, (after7 img t lo6 hi6).fl = some fl ∧ condHolds 1 fl = true)
    (guard4 : cbzIsZero 1 2 (after8 img t lo6 hi6).g = true) :
    RecordedContractN plan E P 6 (site img 5) (site img 21)
      (atSnap s t) (atSnap s (out img t lo6 hi6)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 2, 0, 31, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap)
      (span6 : SpanAt P ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 8)
      (perm6 : ReadOK s a.V ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6)) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem6Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8))) (lo := lo6) (hi := hi6)
      ⟨1, 1, 3, 2, 2⟩ (l.code 6 (by decide)) (l.code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl (fun h => absurd h (by decide)) perm6
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) (rn := 2) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (8)) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)))
      (l.planAt 6 (by decide)) det (l.code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      rfl (fun h => absurd h (by decide)) (by decide) span6 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6),perm6⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) span6 perm6 v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).2), a.V⟩)) := by
    intro u cur snap
    have step7 := stepSubsShiftTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 0, 3, 31⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t lo6 hi6) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap)
      (guard8 : ∃ fl, a.fl = some fl ∧ condHolds 1 fl = true) :
      RecordedContractN plan E P 1 (site img 8) (site img 4)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v8,r8,a8,s8,h8⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 8 4 ⟨524284, 1⟩ true rfl edge8 cur snap guard8.choose_spec.1 guard8.choose_spec.2
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t lo6 hi6) guard8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  have part4 (a : StateSnap)
      (guard4 : cbzIsZero 1 2 a.g = true) :
      RecordedContractN plan E P 1 (site img 4) (site img 20)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v4,r4,a4,s4,h4⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 4 20 ⟨1, 16, 2⟩ true rfl edge4 cur snap guard4
    exact ⟨v4,r4,a4,s4,h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after8 img t lo6 hi6) guard4 v8 a8 s8
  have run4 := run8.append r4
  have log4 := log8.append h4
  clear part4 run8 r4 log8 h4 a8 s8
  have part20 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 20) (site img 21)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step20 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 0, 0⟩) (l.code 20 (by decide)) (l.code 21 (by decide)) (word_continues 20 (by decide)) (word_noRaise 20 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v20,_,r20,a20,s20⟩ := step20 u cur snap
    have h20 := Recorded.noData (P := P) r20 det cur (op := listing.op 20)
      (l.code 20 (by decide)) (l.planAt 20 (by decide))
      (word_continues 20 (by decide)).ne (word_noRaise 20 (by decide)) rfl
    exact ⟨v20,r20,a20,(by dsimp only [atSnap]; exact s20),h20⟩
  obtain ⟨v20,r20,a20,s20,h20⟩ := part20 (after4 img t lo6 hi6) v4 a4 s4
  have run20 := run4.append r20
  have log20 := log4.append h20
  clear part20 run4 r20 log4 h20 a4 s4
  exact ⟨v20,run20,a20,s20,log20⟩

end path2

namespace path3
def after5 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after6 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(((after5 img t).g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after6 img t lo6 hi6).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).1, (after6 img t lo6 hi6).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).2), (after6 img t lo6 hi6).V⟩

def after8 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  (after7 img t lo6 hi6)

def after4 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  { (after8 img t lo6 hi6) with fl := none }

def out (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap := (after4 img t lo6 hi6)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64)
    (span6 : SpanAt P ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 8)
    (perm6 : ReadOK s (after5 img t).V ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6))
    (guard8 : ∃ fl, (after7 img t lo6 hi6).fl = some fl ∧ condHolds 1 fl = true)
    (guard4 : cbzIsZero 1 2 (after8 img t lo6 hi6).g = false) :
    RecordedContractN plan E P 5 (site img 5) (site img 5)
      (atSnap s t) (atSnap s (out img t lo6 hi6)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 2, 0, 31, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap)
      (span6 : SpanAt P ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 8)
      (perm6 : ReadOK s a.V ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6)) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem6Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8))) (lo := lo6) (hi := hi6)
      ⟨1, 1, 3, 2, 2⟩ (l.code 6 (by decide)) (l.code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl (fun h => absurd h (by decide)) perm6
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) (rn := 2) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (8)) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)))
      (l.planAt 6 (by decide)) det (l.code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      rfl (fun h => absurd h (by decide)) (by decide) span6 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6),perm6⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) span6 perm6 v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).2), a.V⟩)) := by
    intro u cur snap
    have step7 := stepSubsShiftTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 0, 3, 31⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t lo6 hi6) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap)
      (guard8 : ∃ fl, a.fl = some fl ∧ condHolds 1 fl = true) :
      RecordedContractN plan E P 1 (site img 8) (site img 4)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v8,r8,a8,s8,h8⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 8 4 ⟨524284, 1⟩ true rfl edge8 cur snap guard8.choose_spec.1 guard8.choose_spec.2
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t lo6 hi6) guard8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  have part4 (a : StateSnap)
      (guard4 : cbzIsZero 1 2 a.g = false) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v4,r4,a4,s4,h4⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 4 20 ⟨1, 16, 2⟩ false rfl edge4 cur snap guard4
    exact ⟨v4,r4,a4,s4,h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after8 img t lo6 hi6) guard4 v8 a8 s8
  have run4 := run8.append r4
  have log4 := log8.append h4
  clear part4 run8 r4 log8 h4 a8 s8
  exact ⟨v4,run4,a4,s4,log4⟩

end path3

namespace path4
def after5 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after6 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(((after5 img t).g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after6 img t lo6 hi6).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).1, (after6 img t lo6 hi6).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).2), (after6 img t lo6 hi6).V⟩

def after8 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  (after7 img t lo6 hi6)

def after9 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ByteAccess.savePair (after8 img t lo6 hi6) ⟨1, 126, 30, 31, 29⟩ ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after10 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after9 img t lo6 hi6).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) (after9 img t lo6 hi6).g (after9 img t lo6 hi6).sp 0#4)).1, (after9 img t lo6 hi6).sp, (after9 img t lo6 hi6).fl, (after9 img t lo6 hi6).V⟩

def after11 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨(((after10 img t lo6 hi6)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), ((after10 img t lo6 hi6)).sp, ((after10 img t lo6 hi6)).fl, ((after10 img t lo6 hi6)).V⟩ : StateSnap)

def after12 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  { (after11 img t lo6 hi6 d11) with fl := none }

def after22 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨((after12 img t lo6 hi6 d11)).g, ((after12 img t lo6 hi6 d11)).sp, ((after12 img t lo6 hi6 d11)).fl, patch ((after12 img t lo6 hi6 d11)).V (((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr ((after12 img t lo6 hi6 d11)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after23 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  { (after22 img t lo6 hi6 d11) with fl := none }

def after15 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨((after23 img t lo6 hi6 d11)).g, ((after23 img t lo6 hi6 d11)).sp, ((after23 img t lo6 hi6 d11)).fl, patch ((after23 img t lo6 hi6 d11)).V (((baseOf ((after23 img t lo6 hi6 d11)).g ((after23 img t lo6 hi6 d11)).sp 2 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr ((after23 img t lo6 hi6 d11)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap := (after15 img t lo6 hi6 d11)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64)
    (span6 : SpanAt P ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 8)
    (perm6 : ReadOK s (after5 img t).V ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6))
    (guard8 : ∃ fl, (after7 img t lo6 hi6).fl = some fl ∧ condHolds 1 fl = false)
    (span9 : SpanAt P ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack9 : stackOK (after8 img t lo6 hi6).sp 31)
    (perm9 : WriteNormalOK E s ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16)
    (span11 : SpanAt P ((baseOf ((after10 img t lo6 hi6)).g ((after10 img t lo6 hi6)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm11 : ReadOK s (after10 img t lo6 hi6).V ((baseOf ((after10 img t lo6 hi6)).g ((after10 img t lo6 hi6)).sp 0 + BitVec.ofInt 64 (0))) 8 d11)
    (guard12 : cbzIsZero 1 1 (after11 img t lo6 hi6 d11).g = true)
    (span22 : SpanAt P ((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (0))) 8 8)
    (perm22 : WriteNormalOK E s ((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (0))) 8)
    (guard23 : (!cbzIsZero 1 2 (after22 img t lo6 hi6 d11).g) = true)
    (span15 : SpanAt P ((baseOf ((after23 img t lo6 hi6 d11)).g ((after23 img t lo6 hi6 d11)).sp 2 + BitVec.ofInt 64 (0))) 8 8)
    (perm15 : WriteNormalOK E s ((baseOf ((after23 img t lo6 hi6 d11)).g ((after23 img t lo6 hi6 d11)).sp 2 + BitVec.ofInt 64 (0))) 8) :
    RecordedContractN plan E P 11 (site img 5) (site img 16)
      (atSnap s t) (atSnap s (out img t lo6 hi6 d11)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 2, 0, 31, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap)
      (span6 : SpanAt P ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 8)
      (perm6 : ReadOK s a.V ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6)) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem6Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8))) (lo := lo6) (hi := hi6)
      ⟨1, 1, 3, 2, 2⟩ (l.code 6 (by decide)) (l.code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl (fun h => absurd h (by decide)) perm6
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) (rn := 2) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (8)) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)))
      (l.planAt 6 (by decide)) det (l.code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      rfl (fun h => absurd h (by decide)) (by decide) span6 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6),perm6⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) span6 perm6 v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).2), a.V⟩)) := by
    intro u cur snap
    have step7 := stepSubsShiftTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 0, 3, 31⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t lo6 hi6) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap)
      (guard8 : ∃ fl, a.fl = some fl ∧ condHolds 1 fl = false) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v8,r8,a8,s8,h8⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 8 4 ⟨524284, 1⟩ false rfl edge8 cur snap guard8.choose_spec.1 guard8.choose_spec.2
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t lo6 hi6) guard8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  have part9 (a : StateSnap)
      (span9 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack9 : stackOK a.sp 31)
      (perm9 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem9Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 9 (by decide)) (l.code 10 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack9 perm9.toWriteOK (beq_iff_eq.mpr span9.aligned)
    have mem9 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 9 (by decide)) det (l.code 9 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) rfl
      rfl stack9 (by decide) span9 perm9 mem9Timed
    obtain ⟨v9,r9,a9,s9,h9⟩ := mem9 u cur snap
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t lo6 hi6) span9 stack9 perm9 v8 a8 s8
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear part9 run8 r9 log8 h9 a8 s8
  have part10 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step10 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v10,_,r10,a10,s10⟩ := step10 u cur snap
    have h10 := Recorded.noData (P := P) r10 det cur (op := listing.op 10)
      (l.code 10 (by decide)) (l.planAt 10 (by decide))
      (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
    exact ⟨v10,r10,a10,(by dsimp only [atSnap]; exact s10),h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after9 img t lo6 hi6) v9 a9 s9
  have run10 := run9.append r10
  have log10 := log9.append h10
  clear part10 run9 r10 log9 h10 a9 s9
  have part11 (a : StateSnap)
      (span11 : SpanAt P ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 8)
      (perm11 : ReadOK s a.V ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 d11) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem11Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,1⟩ (d11)
      ((l).code 11 (by decide)) ((l).code 12 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm11) (beq_iff_eq.mpr (span11).aligned)
    have mem11 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 0) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))))
      ((l).planAt 11 (by decide)) (det) ((l).code 11 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span11) ⟨rfl,(d11),(perm11)⟩ mem11Timed
    obtain ⟨v11,r11,a11,s11,h11⟩ := mem11 u cur snap
    exact ⟨v11,r11,a11,s11,h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 (after10 img t lo6 hi6) span11 perm11 v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear part11 run10 r11 log10 h11 a10 s10
  have part12 (a : StateSnap)
      (guard12 : cbzIsZero 1 1 a.g = true) :
      RecordedContractN plan E P 1 (site img 12) (site img 22)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v12,r12,a12,s12,h12⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 12 22 ⟨1, 10, 1⟩ true rfl edge12 cur snap guard12
    exact ⟨v12,r12,a12,s12,h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 (after11 img t lo6 hi6 d11) guard12 v11 a11 s11
  have run12 := run11.append r12
  have log12 := log11.append h12
  clear part12 run11 r12 log11 h12 a11 s11
  have part22 (a : StateSnap)
      (span22 : SpanAt P ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0))) 8 8)
      (perm22 : WriteNormalOK E s ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0))) 8) :
      RecordedContractN plan E P 1 (site img 22) (site img 23)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem22Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0)))) ⟨1,0,4,2⟩
      ((l).code 22 (by decide)) ((l).code 23 (by decide))
      (word_continues 22 (by decide)) (word_noRaise 22 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm22).toWriteOK (beq_iff_eq.mpr (span22).aligned)
    have mem22 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 4) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0))))
      ((l).planAt 22 (by decide)) (det) ((l).code 22 (by decide))
      (word_continues 22 (by decide)) (word_noRaise 22 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span22) (perm22) mem22Timed
    obtain ⟨v22,r22,a22,s22,h22⟩ := mem22 u cur snap
    exact ⟨v22,r22,a22,s22,h22⟩
  obtain ⟨v22,r22,a22,s22,h22⟩ := part22 (after12 img t lo6 hi6 d11) span22 perm22 v12 a12 s12
  have run22 := run12.append r22
  have log22 := log12.append h22
  clear part22 run12 r22 log12 h22 a12 s12
  have part23 (a : StateSnap)
      (guard23 : (!cbzIsZero 1 2 a.g) = true) :
      RecordedContractN plan E P 1 (site img 23) (site img 15)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq23 : Table.destination (Layout.pc (img.forgetPC) listing 23) 524280#19 = Layout.pc (img.forgetPC) listing 15 :=
      bcond_taken_eq (img.forgetPC) listing.entry 23 15 524280 (by decide +kernel)
    have step23 := stepCbnzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) ⟨1, 524280, 2⟩
      (l.code 23 (by decide)) (l.code 15 (by decide))
      (word_continues 23 (by decide)) (word_noRaise 23 (by decide)) (by decide +kernel) rfl
      (by change (Table.destination (Layout.pc (img.forgetPC) listing 23) 524280#19).toNat < 2 ^ 55
          rw [eq23]
          have := good.low _ _ (l.code 15 (by decide))
          omega)
      (by dsimp only; rw [guard23]; exact eq23)
    obtain ⟨v23,_,r23,a23,s23⟩ := step23 u cur snap
    have h23 := Recorded.noData (P := P) r23 det cur (op := listing.op 23)
      (l.code 23 (by decide)) (l.planAt 23 (by decide))
      (word_continues 23 (by decide)).ne (word_noRaise 23 (by decide)) rfl
    exact ⟨v23,r23,a23,s23,h23⟩
  obtain ⟨v23,r23,a23,s23,h23⟩ := part23 (after22 img t lo6 hi6 d11) guard23 v22 a22 s22
  have run23 := run22.append r23
  have log23 := log22.append h23
  clear part23 run22 r23 log22 h23 a22 s22
  have part15 (a : StateSnap)
      (span15 : SpanAt P ((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0))) 8 8)
      (perm15 : WriteNormalOK E s ((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0))) 8) :
      RecordedContractN plan E P 1 (site img 15) (site img 16)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem15Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0)))) ⟨1,0,2,1⟩
      ((l).code 15 (by decide)) ((l).code 16 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm15).toWriteOK (beq_iff_eq.mpr (span15).aligned)
    have mem15 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 2) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0))))
      ((l).planAt 15 (by decide)) (det) ((l).code 15 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span15) (perm15) mem15Timed
    obtain ⟨v15,r15,a15,s15,h15⟩ := mem15 u cur snap
    exact ⟨v15,r15,a15,s15,h15⟩
  obtain ⟨v15,r15,a15,s15,h15⟩ := part15 (after23 img t lo6 hi6 d11) span15 perm15 v23 a23 s23
  have run15 := run23.append r15
  have log15 := log23.append h15
  clear part15 run23 r15 log23 h15 a23 s23
  exact ⟨v15,run15,a15,s15,log15⟩

end path4

namespace path5
def after5 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after6 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(((after5 img t).g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after6 img t lo6 hi6).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).1, (after6 img t lo6 hi6).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).2), (after6 img t lo6 hi6).V⟩

def after8 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  (after7 img t lo6 hi6)

def after9 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ByteAccess.savePair (after8 img t lo6 hi6) ⟨1, 126, 30, 31, 29⟩ ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after10 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after9 img t lo6 hi6).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) (after9 img t lo6 hi6).g (after9 img t lo6 hi6).sp 0#4)).1, (after9 img t lo6 hi6).sp, (after9 img t lo6 hi6).fl, (after9 img t lo6 hi6).V⟩

def after11 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨(((after10 img t lo6 hi6)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), ((after10 img t lo6 hi6)).sp, ((after10 img t lo6 hi6)).fl, ((after10 img t lo6 hi6)).V⟩ : StateSnap)

def after12 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  { (after11 img t lo6 hi6 d11) with fl := none }

def after22 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨((after12 img t lo6 hi6 d11)).g, ((after12 img t lo6 hi6 d11)).sp, ((after12 img t lo6 hi6 d11)).fl, patch ((after12 img t lo6 hi6 d11)).V (((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr ((after12 img t lo6 hi6 d11)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after23 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  { (after22 img t lo6 hi6 d11) with fl := none }

def after24 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨((after23 img t lo6 hi6 d11)).g, ((after23 img t lo6 hi6 d11)).sp, ((after23 img t lo6 hi6 d11)).fl, patch ((after23 img t lo6 hi6 d11)).V (((baseOf ((after23 img t lo6 hi6 d11)).g ((after23 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr ((after23 img t lo6 hi6 d11)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap := (after24 img t lo6 hi6 d11)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64)
    (span6 : SpanAt P ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 8)
    (perm6 : ReadOK s (after5 img t).V ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6))
    (guard8 : ∃ fl, (after7 img t lo6 hi6).fl = some fl ∧ condHolds 1 fl = false)
    (span9 : SpanAt P ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack9 : stackOK (after8 img t lo6 hi6).sp 31)
    (perm9 : WriteNormalOK E s ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16)
    (span11 : SpanAt P ((baseOf ((after10 img t lo6 hi6)).g ((after10 img t lo6 hi6)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm11 : ReadOK s (after10 img t lo6 hi6).V ((baseOf ((after10 img t lo6 hi6)).g ((after10 img t lo6 hi6)).sp 0 + BitVec.ofInt 64 (0))) 8 d11)
    (guard12 : cbzIsZero 1 1 (after11 img t lo6 hi6 d11).g = true)
    (span22 : SpanAt P ((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (0))) 8 8)
    (perm22 : WriteNormalOK E s ((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (0))) 8)
    (guard23 : (!cbzIsZero 1 2 (after22 img t lo6 hi6 d11).g) = false)
    (span24 : SpanAt P ((baseOf ((after23 img t lo6 hi6 d11)).g ((after23 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (8))) 8 8)
    (perm24 : WriteNormalOK E s ((baseOf ((after23 img t lo6 hi6 d11)).g ((after23 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (8))) 8) :
    RecordedContractN plan E P 11 (site img 5) (site img 25)
      (atSnap s t) (atSnap s (out img t lo6 hi6 d11)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 2, 0, 31, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap)
      (span6 : SpanAt P ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 8)
      (perm6 : ReadOK s a.V ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6)) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem6Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8))) (lo := lo6) (hi := hi6)
      ⟨1, 1, 3, 2, 2⟩ (l.code 6 (by decide)) (l.code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl (fun h => absurd h (by decide)) perm6
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) (rn := 2) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (8)) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)))
      (l.planAt 6 (by decide)) det (l.code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      rfl (fun h => absurd h (by decide)) (by decide) span6 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6),perm6⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) span6 perm6 v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).2), a.V⟩)) := by
    intro u cur snap
    have step7 := stepSubsShiftTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 0, 3, 31⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t lo6 hi6) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap)
      (guard8 : ∃ fl, a.fl = some fl ∧ condHolds 1 fl = false) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v8,r8,a8,s8,h8⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 8 4 ⟨524284, 1⟩ false rfl edge8 cur snap guard8.choose_spec.1 guard8.choose_spec.2
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t lo6 hi6) guard8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  have part9 (a : StateSnap)
      (span9 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack9 : stackOK a.sp 31)
      (perm9 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem9Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 9 (by decide)) (l.code 10 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack9 perm9.toWriteOK (beq_iff_eq.mpr span9.aligned)
    have mem9 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 9 (by decide)) det (l.code 9 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) rfl
      rfl stack9 (by decide) span9 perm9 mem9Timed
    obtain ⟨v9,r9,a9,s9,h9⟩ := mem9 u cur snap
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t lo6 hi6) span9 stack9 perm9 v8 a8 s8
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear part9 run8 r9 log8 h9 a8 s8
  have part10 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step10 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v10,_,r10,a10,s10⟩ := step10 u cur snap
    have h10 := Recorded.noData (P := P) r10 det cur (op := listing.op 10)
      (l.code 10 (by decide)) (l.planAt 10 (by decide))
      (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
    exact ⟨v10,r10,a10,(by dsimp only [atSnap]; exact s10),h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after9 img t lo6 hi6) v9 a9 s9
  have run10 := run9.append r10
  have log10 := log9.append h10
  clear part10 run9 r10 log9 h10 a9 s9
  have part11 (a : StateSnap)
      (span11 : SpanAt P ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 8)
      (perm11 : ReadOK s a.V ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 d11) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem11Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,1⟩ (d11)
      ((l).code 11 (by decide)) ((l).code 12 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm11) (beq_iff_eq.mpr (span11).aligned)
    have mem11 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 0) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))))
      ((l).planAt 11 (by decide)) (det) ((l).code 11 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span11) ⟨rfl,(d11),(perm11)⟩ mem11Timed
    obtain ⟨v11,r11,a11,s11,h11⟩ := mem11 u cur snap
    exact ⟨v11,r11,a11,s11,h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 (after10 img t lo6 hi6) span11 perm11 v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear part11 run10 r11 log10 h11 a10 s10
  have part12 (a : StateSnap)
      (guard12 : cbzIsZero 1 1 a.g = true) :
      RecordedContractN plan E P 1 (site img 12) (site img 22)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v12,r12,a12,s12,h12⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 12 22 ⟨1, 10, 1⟩ true rfl edge12 cur snap guard12
    exact ⟨v12,r12,a12,s12,h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 (after11 img t lo6 hi6 d11) guard12 v11 a11 s11
  have run12 := run11.append r12
  have log12 := log11.append h12
  clear part12 run11 r12 log11 h12 a11 s11
  have part22 (a : StateSnap)
      (span22 : SpanAt P ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0))) 8 8)
      (perm22 : WriteNormalOK E s ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0))) 8) :
      RecordedContractN plan E P 1 (site img 22) (site img 23)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem22Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0)))) ⟨1,0,4,2⟩
      ((l).code 22 (by decide)) ((l).code 23 (by decide))
      (word_continues 22 (by decide)) (word_noRaise 22 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm22).toWriteOK (beq_iff_eq.mpr (span22).aligned)
    have mem22 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 4) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (0))))
      ((l).planAt 22 (by decide)) (det) ((l).code 22 (by decide))
      (word_continues 22 (by decide)) (word_noRaise 22 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span22) (perm22) mem22Timed
    obtain ⟨v22,r22,a22,s22,h22⟩ := mem22 u cur snap
    exact ⟨v22,r22,a22,s22,h22⟩
  obtain ⟨v22,r22,a22,s22,h22⟩ := part22 (after12 img t lo6 hi6 d11) span22 perm22 v12 a12 s12
  have run22 := run12.append r22
  have log22 := log12.append h22
  clear part22 run12 r22 log12 h22 a12 s12
  have part23 (a : StateSnap)
      (guard23 : (!cbzIsZero 1 2 a.g) = false) :
      RecordedContractN plan E P 1 (site img 23) (site img 24)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    have eq23 : Table.destination (Layout.pc (img.forgetPC) listing 23) 524280#19 = Layout.pc (img.forgetPC) listing 15 :=
      bcond_taken_eq (img.forgetPC) listing.entry 23 15 524280 (by decide +kernel)
    have step23 := stepCbnzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) ⟨1, 524280, 2⟩
      (l.code 23 (by decide)) (l.code 24 (by decide))
      (word_continues 23 (by decide)) (word_noRaise 23 (by decide)) (by decide +kernel) rfl
      (by change (Table.destination (Layout.pc (img.forgetPC) listing 23) 524280#19).toNat < 2 ^ 55
          rw [eq23]
          have := good.low _ _ (l.code 15 (by decide))
          omega)
      (by dsimp only; rw [guard23]; simp [Layout.pc, BitVec.add_assoc])
    obtain ⟨v23,_,r23,a23,s23⟩ := step23 u cur snap
    have h23 := Recorded.noData (P := P) r23 det cur (op := listing.op 23)
      (l.code 23 (by decide)) (l.planAt 23 (by decide))
      (word_continues 23 (by decide)).ne (word_noRaise 23 (by decide)) rfl
    exact ⟨v23,r23,a23,s23,h23⟩
  obtain ⟨v23,r23,a23,s23,h23⟩ := part23 (after22 img t lo6 hi6 d11) guard23 v22 a22 s22
  have run23 := run22.append r23
  have log23 := log22.append h23
  clear part23 run22 r23 log22 h23 a22 s22
  have part24 (a : StateSnap)
      (span24 : SpanAt P ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8))) 8 8)
      (perm24 : WriteNormalOK E s ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8))) 8) :
      RecordedContractN plan E P 1 (site img 24) (site img 25)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem24Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8)))) ⟨1,1,4,1⟩
      ((l).code 24 (by decide)) ((l).code 25 (by decide))
      (word_continues 24 (by decide)) (word_noRaise 24 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm24).toWriteOK (beq_iff_eq.mpr (span24).aligned)
    have mem24 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 4) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8))))
      ((l).planAt 24 (by decide)) (det) ((l).code 24 (by decide))
      (word_continues 24 (by decide)) (word_noRaise 24 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span24) (perm24) mem24Timed
    obtain ⟨v24,r24,a24,s24,h24⟩ := mem24 u cur snap
    exact ⟨v24,r24,a24,s24,h24⟩
  obtain ⟨v24,r24,a24,s24,h24⟩ := part24 (after23 img t lo6 hi6 d11) span24 perm24 v23 a23 s23
  have run24 := run23.append r24
  have log24 := log23.append h24
  clear part24 run23 r24 log23 h24 a23 s23
  exact ⟨v24,run24,a24,s24,log24⟩

end path5

namespace path6
def after5 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after6 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(((after5 img t).g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after6 img t lo6 hi6).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).1, (after6 img t lo6 hi6).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).2), (after6 img t lo6 hi6).V⟩

def after8 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  (after7 img t lo6 hi6)

def after9 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ByteAccess.savePair (after8 img t lo6 hi6) ⟨1, 126, 30, 31, 29⟩ ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after10 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after9 img t lo6 hi6).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) (after9 img t lo6 hi6).g (after9 img t lo6 hi6).sp 0#4)).1, (after9 img t lo6 hi6).sp, (after9 img t lo6 hi6).fl, (after9 img t lo6 hi6).V⟩

def after11 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨(((after10 img t lo6 hi6)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), ((after10 img t lo6 hi6)).sp, ((after10 img t lo6 hi6)).fl, ((after10 img t lo6 hi6)).V⟩ : StateSnap)

def after12 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  { (after11 img t lo6 hi6 d11) with fl := none }

def after13 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨((after12 img t lo6 hi6 d11)).g, ((after12 img t lo6 hi6 d11)).sp, ((after12 img t lo6 hi6 d11)).fl, patch ((after12 img t lo6 hi6 d11)).V (((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 1 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr ((after12 img t lo6 hi6 d11)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after14 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  { (after13 img t lo6 hi6 d11) with fl := none }

def after24 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨((after14 img t lo6 hi6 d11)).g, ((after14 img t lo6 hi6 d11)).sp, ((after14 img t lo6 hi6 d11)).fl, patch ((after14 img t lo6 hi6 d11)).V (((baseOf ((after14 img t lo6 hi6 d11)).g ((after14 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr ((after14 img t lo6 hi6 d11)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap := (after24 img t lo6 hi6 d11)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64)
    (span6 : SpanAt P ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 8)
    (perm6 : ReadOK s (after5 img t).V ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6))
    (guard8 : ∃ fl, (after7 img t lo6 hi6).fl = some fl ∧ condHolds 1 fl = false)
    (span9 : SpanAt P ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack9 : stackOK (after8 img t lo6 hi6).sp 31)
    (perm9 : WriteNormalOK E s ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16)
    (span11 : SpanAt P ((baseOf ((after10 img t lo6 hi6)).g ((after10 img t lo6 hi6)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm11 : ReadOK s (after10 img t lo6 hi6).V ((baseOf ((after10 img t lo6 hi6)).g ((after10 img t lo6 hi6)).sp 0 + BitVec.ofInt 64 (0))) 8 d11)
    (guard12 : cbzIsZero 1 1 (after11 img t lo6 hi6 d11).g = false)
    (span13 : SpanAt P ((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 1 + BitVec.ofInt 64 (8))) 8 8)
    (perm13 : WriteNormalOK E s ((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 1 + BitVec.ofInt 64 (8))) 8)
    (guard14 : cbzIsZero 1 2 (after13 img t lo6 hi6 d11).g = true)
    (span24 : SpanAt P ((baseOf ((after14 img t lo6 hi6 d11)).g ((after14 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (8))) 8 8)
    (perm24 : WriteNormalOK E s ((baseOf ((after14 img t lo6 hi6 d11)).g ((after14 img t lo6 hi6 d11)).sp 4 + BitVec.ofInt 64 (8))) 8) :
    RecordedContractN plan E P 11 (site img 5) (site img 25)
      (atSnap s t) (atSnap s (out img t lo6 hi6 d11)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 2, 0, 31, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap)
      (span6 : SpanAt P ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 8)
      (perm6 : ReadOK s a.V ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6)) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem6Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8))) (lo := lo6) (hi := hi6)
      ⟨1, 1, 3, 2, 2⟩ (l.code 6 (by decide)) (l.code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl (fun h => absurd h (by decide)) perm6
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) (rn := 2) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (8)) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)))
      (l.planAt 6 (by decide)) det (l.code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      rfl (fun h => absurd h (by decide)) (by decide) span6 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6),perm6⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) span6 perm6 v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).2), a.V⟩)) := by
    intro u cur snap
    have step7 := stepSubsShiftTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 0, 3, 31⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t lo6 hi6) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap)
      (guard8 : ∃ fl, a.fl = some fl ∧ condHolds 1 fl = false) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v8,r8,a8,s8,h8⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 8 4 ⟨524284, 1⟩ false rfl edge8 cur snap guard8.choose_spec.1 guard8.choose_spec.2
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t lo6 hi6) guard8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  have part9 (a : StateSnap)
      (span9 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack9 : stackOK a.sp 31)
      (perm9 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem9Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 9 (by decide)) (l.code 10 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack9 perm9.toWriteOK (beq_iff_eq.mpr span9.aligned)
    have mem9 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 9 (by decide)) det (l.code 9 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) rfl
      rfl stack9 (by decide) span9 perm9 mem9Timed
    obtain ⟨v9,r9,a9,s9,h9⟩ := mem9 u cur snap
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t lo6 hi6) span9 stack9 perm9 v8 a8 s8
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear part9 run8 r9 log8 h9 a8 s8
  have part10 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step10 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v10,_,r10,a10,s10⟩ := step10 u cur snap
    have h10 := Recorded.noData (P := P) r10 det cur (op := listing.op 10)
      (l.code 10 (by decide)) (l.planAt 10 (by decide))
      (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
    exact ⟨v10,r10,a10,(by dsimp only [atSnap]; exact s10),h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after9 img t lo6 hi6) v9 a9 s9
  have run10 := run9.append r10
  have log10 := log9.append h10
  clear part10 run9 r10 log9 h10 a9 s9
  have part11 (a : StateSnap)
      (span11 : SpanAt P ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 8)
      (perm11 : ReadOK s a.V ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 d11) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem11Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,1⟩ (d11)
      ((l).code 11 (by decide)) ((l).code 12 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm11) (beq_iff_eq.mpr (span11).aligned)
    have mem11 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 0) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))))
      ((l).planAt 11 (by decide)) (det) ((l).code 11 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span11) ⟨rfl,(d11),(perm11)⟩ mem11Timed
    obtain ⟨v11,r11,a11,s11,h11⟩ := mem11 u cur snap
    exact ⟨v11,r11,a11,s11,h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 (after10 img t lo6 hi6) span11 perm11 v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear part11 run10 r11 log10 h11 a10 s10
  have part12 (a : StateSnap)
      (guard12 : cbzIsZero 1 1 a.g = false) :
      RecordedContractN plan E P 1 (site img 12) (site img 13)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v12,r12,a12,s12,h12⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 12 22 ⟨1, 10, 1⟩ false rfl edge12 cur snap guard12
    exact ⟨v12,r12,a12,s12,h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 (after11 img t lo6 hi6 d11) guard12 v11 a11 s11
  have run12 := run11.append r12
  have log12 := log11.append h12
  clear part12 run11 r12 log11 h12 a11 s11
  have part13 (a : StateSnap)
      (span13 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))) 8 8)
      (perm13 : WriteNormalOK E s ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))) 8) :
      RecordedContractN plan E P 1 (site img 13) (site img 14)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem13Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8)))) ⟨1,1,1,2⟩
      ((l).code 13 (by decide)) ((l).code 14 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm13).toWriteOK (beq_iff_eq.mpr (span13).aligned)
    have mem13 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 1) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))))
      ((l).planAt 13 (by decide)) (det) ((l).code 13 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span13) (perm13) mem13Timed
    obtain ⟨v13,r13,a13,s13,h13⟩ := mem13 u cur snap
    exact ⟨v13,r13,a13,s13,h13⟩
  obtain ⟨v13,r13,a13,s13,h13⟩ := part13 (after12 img t lo6 hi6 d11) span13 perm13 v12 a12 s12
  have run13 := run12.append r13
  have log13 := log12.append h13
  clear part13 run12 r13 log12 h13 a12 s12
  have part14 (a : StateSnap)
      (guard14 : cbzIsZero 1 2 a.g = true) :
      RecordedContractN plan E P 1 (site img 14) (site img 24)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v14,r14,a14,s14,h14⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 14 24 ⟨1, 10, 2⟩ true rfl edge14 cur snap guard14
    exact ⟨v14,r14,a14,s14,h14⟩
  obtain ⟨v14,r14,a14,s14,h14⟩ := part14 (after13 img t lo6 hi6 d11) guard14 v13 a13 s13
  have run14 := run13.append r14
  have log14 := log13.append h14
  clear part14 run13 r14 log13 h14 a13 s13
  have part24 (a : StateSnap)
      (span24 : SpanAt P ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8))) 8 8)
      (perm24 : WriteNormalOK E s ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8))) 8) :
      RecordedContractN plan E P 1 (site img 24) (site img 25)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem24Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8)))) ⟨1,1,4,1⟩
      ((l).code 24 (by decide)) ((l).code 25 (by decide))
      (word_continues 24 (by decide)) (word_noRaise 24 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm24).toWriteOK (beq_iff_eq.mpr (span24).aligned)
    have mem24 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 4) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (a).g (a).sp 4 + BitVec.ofInt 64 (8))))
      ((l).planAt 24 (by decide)) (det) ((l).code 24 (by decide))
      (word_continues 24 (by decide)) (word_noRaise 24 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span24) (perm24) mem24Timed
    obtain ⟨v24,r24,a24,s24,h24⟩ := mem24 u cur snap
    exact ⟨v24,r24,a24,s24,h24⟩
  obtain ⟨v24,r24,a24,s24,h24⟩ := part24 (after14 img t lo6 hi6 d11) span24 perm24 v14 a14 s14
  have run24 := run14.append r24
  have log24 := log14.append h24
  clear part24 run14 r24 log14 h24 a14 s14
  exact ⟨v24,run24,a24,s24,log24⟩

end path6

namespace path7
def after5 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr t.g)).1, t.sp, t.fl, t.V⟩

def after6 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(((after5 img t).g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after6 img t lo6 hi6).g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).1, (after6 img t lo6 hi6).sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after6 img t lo6 hi6).g)).2), (after6 img t lo6 hi6).V⟩

def after8 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  (after7 img t lo6 hi6)

def after9 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ByteAccess.savePair (after8 img t lo6 hi6) ⟨1, 126, 30, 31, 29⟩ ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after10 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after9 img t lo6 hi6).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) (after9 img t lo6 hi6).g (after9 img t lo6 hi6).sp 0#4)).1, (after9 img t lo6 hi6).sp, (after9 img t lo6 hi6).fl, (after9 img t lo6 hi6).V⟩

def after11 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨(((after10 img t lo6 hi6)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), ((after10 img t lo6 hi6)).sp, ((after10 img t lo6 hi6)).fl, ((after10 img t lo6 hi6)).V⟩ : StateSnap)

def after12 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  { (after11 img t lo6 hi6 d11) with fl := none }

def after13 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨((after12 img t lo6 hi6 d11)).g, ((after12 img t lo6 hi6 d11)).sp, ((after12 img t lo6 hi6 d11)).fl, patch ((after12 img t lo6 hi6 d11)).V (((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 1 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr ((after12 img t lo6 hi6 d11)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after14 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  { (after13 img t lo6 hi6 d11) with fl := none }

def after15 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap :=
  (⟨((after14 img t lo6 hi6 d11)).g, ((after14 img t lo6 hi6 d11)).sp, ((after14 img t lo6 hi6 d11)).fl, patch ((after14 img t lo6 hi6 d11)).V (((baseOf ((after14 img t lo6 hi6 d11)).g ((after14 img t lo6 hi6 d11)).sp 2 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr ((after14 img t lo6 hi6 d11)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64) : StateSnap := (after15 img t lo6 hi6 d11)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (d11 : BitVec 64)
    (span6 : SpanAt P ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 8)
    (perm6 : ReadOK s (after5 img t).V ((baseOf (after5 img t).g (after5 img t).sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6))
    (guard8 : ∃ fl, (after7 img t lo6 hi6).fl = some fl ∧ condHolds 1 fl = false)
    (span9 : SpanAt P ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack9 : stackOK (after8 img t lo6 hi6).sp 31)
    (perm9 : WriteNormalOK E s ((after8 img t lo6 hi6).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16)
    (span11 : SpanAt P ((baseOf ((after10 img t lo6 hi6)).g ((after10 img t lo6 hi6)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm11 : ReadOK s (after10 img t lo6 hi6).V ((baseOf ((after10 img t lo6 hi6)).g ((after10 img t lo6 hi6)).sp 0 + BitVec.ofInt 64 (0))) 8 d11)
    (guard12 : cbzIsZero 1 1 (after11 img t lo6 hi6 d11).g = false)
    (span13 : SpanAt P ((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 1 + BitVec.ofInt 64 (8))) 8 8)
    (perm13 : WriteNormalOK E s ((baseOf ((after12 img t lo6 hi6 d11)).g ((after12 img t lo6 hi6 d11)).sp 1 + BitVec.ofInt 64 (8))) 8)
    (guard14 : cbzIsZero 1 2 (after13 img t lo6 hi6 d11).g = false)
    (span15 : SpanAt P ((baseOf ((after14 img t lo6 hi6 d11)).g ((after14 img t lo6 hi6 d11)).sp 2 + BitVec.ofInt 64 (0))) 8 8)
    (perm15 : WriteNormalOK E s ((baseOf ((after14 img t lo6 hi6 d11)).g ((after14 img t lo6 hi6 d11)).sp 2 + BitVec.ofInt 64 (0))) 8) :
    RecordedContractN plan E P 11 (site img 5) (site img 16)
      (atSnap s t) (atSnap s (out img t lo6 hi6 d11)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 2, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 2, 0, 31, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap)
      (span6 : SpanAt P ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 8)
      (perm6 : ReadOK s a.V ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6)) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem6Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8))) (lo := lo6) (hi := hi6)
      ⟨1, 1, 3, 2, 2⟩ (l.code 6 (by decide)) (l.code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl (fun h => absurd h (by decide)) perm6
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 2 lo6).setIfInBounds 3 hi6), a.sp, a.fl, a.V⟩)) (rn := 2) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (8)) (b := ((baseOf a.g a.sp 2) + BitVec.ofInt 64 (8)))
      (l.planAt 6 (by decide)) det (l.code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      rfl (fun h => absurd h (by decide)) (by decide) span6 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6),perm6⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) span6 perm6 v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, some ((AddSubShift.result true true (⟨1, 0, 1, 0, 3, 31⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).2), a.V⟩)) := by
    intro u cur snap
    have step7 := stepSubsShiftTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 0, 3, 31⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v7,_,r7,a7,s7⟩ := step7 u cur snap
    have h7 := Recorded.noData (P := P) r7 det cur (op := listing.op 7)
      (l.code 7 (by decide)) (l.planAt 7 (by decide))
      (word_continues 7 (by decide)).ne (word_noRaise 7 (by decide)) rfl
    exact ⟨v7,r7,a7,(by dsimp only [atSnap]; exact s7),h7⟩
  obtain ⟨v7,r7,a7,s7,h7⟩ := part7 (after6 img t lo6 hi6) v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear part7 run6 r7 log6 h7 a6 s6
  have part8 (a : StateSnap)
      (guard8 : ∃ fl, a.fl = some fl ∧ condHolds 1 fl = false) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v8,r8,a8,s8,h8⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 8 4 ⟨524284, 1⟩ false rfl edge8 cur snap guard8.choose_spec.1 guard8.choose_spec.2
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t lo6 hi6) guard8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  have part9 (a : StateSnap)
      (span9 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack9 : stackOK a.sp 31)
      (perm9 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem9Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 9 (by decide)) (l.code 10 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack9 perm9.toWriteOK (beq_iff_eq.mpr span9.aligned)
    have mem9 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 9 (by decide)) det (l.code 9 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) rfl
      rfl stack9 (by decide) span9 perm9 mem9Timed
    obtain ⟨v9,r9,a9,s9,h9⟩ := mem9 u cur snap
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t lo6 hi6) span9 stack9 perm9 v8 a8 s8
  have run9 := run8.append r9
  have log9 := log8.append h9
  clear part9 run8 r9 log8 h9 a8 s8
  have part10 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step10 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v10,_,r10,a10,s10⟩ := step10 u cur snap
    have h10 := Recorded.noData (P := P) r10 det cur (op := listing.op 10)
      (l.code 10 (by decide)) (l.planAt 10 (by decide))
      (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
    exact ⟨v10,r10,a10,(by dsimp only [atSnap]; exact s10),h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after9 img t lo6 hi6) v9 a9 s9
  have run10 := run9.append r10
  have log10 := log9.append h10
  clear part10 run9 r10 log9 h10 a9 s9
  have part11 (a : StateSnap)
      (span11 : SpanAt P ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 8)
      (perm11 : ReadOK s a.V ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))) 8 d11) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem11Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,1⟩ (d11)
      ((l).code 11 (by decide)) ((l).code 12 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm11) (beq_iff_eq.mpr (span11).aligned)
    have mem11 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d11)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 0) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 0 + BitVec.ofInt 64 (0))))
      ((l).planAt 11 (by decide)) (det) ((l).code 11 (by decide))
      (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span11) ⟨rfl,(d11),(perm11)⟩ mem11Timed
    obtain ⟨v11,r11,a11,s11,h11⟩ := mem11 u cur snap
    exact ⟨v11,r11,a11,s11,h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 (after10 img t lo6 hi6) span11 perm11 v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear part11 run10 r11 log10 h11 a10 s10
  have part12 (a : StateSnap)
      (guard12 : cbzIsZero 1 1 a.g = false) :
      RecordedContractN plan E P 1 (site img 12) (site img 13)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v12,r12,a12,s12,h12⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 12 22 ⟨1, 10, 1⟩ false rfl edge12 cur snap guard12
    exact ⟨v12,r12,a12,s12,h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 (after11 img t lo6 hi6 d11) guard12 v11 a11 s11
  have run12 := run11.append r12
  have log12 := log11.append h12
  clear part12 run11 r12 log11 h12 a11 s11
  have part13 (a : StateSnap)
      (span13 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))) 8 8)
      (perm13 : WriteNormalOK E s ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))) 8) :
      RecordedContractN plan E P 1 (site img 13) (site img 14)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem13Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8)))) ⟨1,1,1,2⟩
      ((l).code 13 (by decide)) ((l).code 14 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm13).toWriteOK (beq_iff_eq.mpr (span13).aligned)
    have mem13 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 1) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))))
      ((l).planAt 13 (by decide)) (det) ((l).code 13 (by decide))
      (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span13) (perm13) mem13Timed
    obtain ⟨v13,r13,a13,s13,h13⟩ := mem13 u cur snap
    exact ⟨v13,r13,a13,s13,h13⟩
  obtain ⟨v13,r13,a13,s13,h13⟩ := part13 (after12 img t lo6 hi6 d11) span13 perm13 v12 a12 s12
  have run13 := run12.append r13
  have log13 := log12.append h13
  clear part13 run12 r13 log12 h13 a12 s12
  have part14 (a : StateSnap)
      (guard14 : cbzIsZero 1 2 a.g = false) :
      RecordedContractN plan E P 1 (site img 14) (site img 15)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v14,r14,a14,s14,h14⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 14 24 ⟨1, 10, 2⟩ false rfl edge14 cur snap guard14
    exact ⟨v14,r14,a14,s14,h14⟩
  obtain ⟨v14,r14,a14,s14,h14⟩ := part14 (after13 img t lo6 hi6 d11) guard14 v13 a13 s13
  have run14 := run13.append r14
  have log14 := log13.append h14
  clear part14 run13 r14 log13 h14 a13 s13
  have part15 (a : StateSnap)
      (span15 : SpanAt P ((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0))) 8 8)
      (perm15 : WriteNormalOK E s ((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0))) 8) :
      RecordedContractN plan E P 1 (site img 15) (site img 16)
        (atSnap s a) (atSnap s ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) := by
    intro u cur snap
    have mem15Timed := stepStrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0)))) ⟨1,0,2,1⟩
      ((l).code 15 (by decide)) ((l).code 16 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm15).toWriteOK (beq_iff_eq.mpr (span15).aligned)
    have mem15 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨(a).g, (a).sp, (a).fl, patch (a).V (((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr (a).g))).extractLsb' (8 * j) 8)⟩ : StateSnap))) (rn := 2) (ix := none) (wr := true)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 2 + BitVec.ofInt 64 (0))))
      ((l).planAt 15 (by decide)) (det) ((l).code 15 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span15) (perm15) mem15Timed
    obtain ⟨v15,r15,a15,s15,h15⟩ := mem15 u cur snap
    exact ⟨v15,r15,a15,s15,h15⟩
  obtain ⟨v15,r15,a15,s15,h15⟩ := part15 (after14 img t lo6 hi6 d11) span15 perm15 v14 a14 s14
  have run15 := run14.append r15
  have log15 := log14.append h15
  clear part15 run14 r15 log14 h15 a14 s14
  exact ⟨v15,run15,a15,s15,log15⟩

end path7

namespace path8
def after17 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) t.g), t.sp, t.fl, t.V⟩

def after18 (img : Image) (t : StateSnap) (lo18 : BitVec 64) (hi18 : BitVec 64) : StateSnap :=
  ⟨(((after17 img t).g.setIfInBounds 29 lo18).setIfInBounds 30 hi18), ((after17 img t).sp + BitVec.ofInt 64 (16)), (after17 img t).fl, (after17 img t).V⟩

def out (img : Image) (t : StateSnap) (lo18 : BitVec 64) (hi18 : BitVec 64) : StateSnap := (after18 img t lo18 hi18)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo18 : BitVec 64) (hi18 : BitVec 64)
    (span18 : SpanAt P (after17 img t).sp 16 8)
    (stack18 : stackOK (after17 img t).sp 31)
    (perm18 : ReadOK s (after17 img t).V (after17 img t).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo18 hi18)) :
    RecordedContractN plan E P 2 (site img 17) (site img 19)
      (atSnap s t) (atSnap s (out img t lo18 hi18)) := by
  intro u cur snap
  have part17 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 17) (site img 18)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step17 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 1, 0⟩) (l.code 17 (by decide)) (l.code 18 (by decide)) (word_continues 17 (by decide)) (word_noRaise 17 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v17,_,r17,a17,s17⟩ := step17 u cur snap
    have h17 := Recorded.noData (P := P) r17 det cur (op := listing.op 17)
      (l.code 17 (by decide)) (l.planAt 17 (by decide))
      (word_continues 17 (by decide)).ne (word_noRaise 17 (by decide)) rfl
    exact ⟨v17,r17,a17,(by dsimp only [atSnap]; exact s17),h17⟩
  obtain ⟨v17,r17,a17,s17,h17⟩ := part17 t u cur snap
  clear part17
  have part18 (a : StateSnap)
      (span18 : SpanAt P a.sp 16 8)
      (stack18 : stackOK a.sp 31)
      (perm18 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo18 hi18)) :
      RecordedContractN plan E P 1 (site img 18) (site img 19)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo18).setIfInBounds 30 hi18), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem18Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo18) (hi := hi18)
      ⟨1, 2, 30, 31, 29⟩ (l.code 18 (by decide)) (l.code 19 (by decide))
      (word_continues 18 (by decide)) (word_noRaise 18 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack18 rfl) perm18
    have mem18 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo18).setIfInBounds 30 hi18), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 18 (by decide)) det (l.code 18 (by decide))
      (word_continues 18 (by decide)) (word_noRaise 18 (by decide)) rfl
      (BitVec.add_zero a.sp) stack18 (by decide) span18 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo18 hi18),perm18⟩ mem18Timed
    obtain ⟨v18,r18,a18,s18,h18⟩ := mem18 u cur snap
    exact ⟨v18,r18,a18,s18,h18⟩
  obtain ⟨v18,r18,a18,s18,h18⟩ := part18 (after17 img t) span18 stack18 perm18 v17 a17 s17
  have run18 := r17.append r18
  have log18 := h17.append h18
  clear part18 r17 r18 h17 h18 a17 s17
  exact ⟨v18,run18,a18,s18,log18⟩

end path8

namespace path9
def after26 (_img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) t.g), t.sp, t.fl, t.V⟩

def after27 (img : Image) (t : StateSnap) (lo27 : BitVec 64) (hi27 : BitVec 64) : StateSnap :=
  ⟨(((after26 img t).g.setIfInBounds 29 lo27).setIfInBounds 30 hi27), ((after26 img t).sp + BitVec.ofInt 64 (16)), (after26 img t).fl, (after26 img t).V⟩

def out (img : Image) (t : StateSnap) (lo27 : BitVec 64) (hi27 : BitVec 64) : StateSnap := (after27 img t lo27 hi27)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo27 : BitVec 64) (hi27 : BitVec 64)
    (span27 : SpanAt P (after26 img t).sp 16 8)
    (stack27 : stackOK (after26 img t).sp 31)
    (perm27 : ReadOK s (after26 img t).V (after26 img t).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo27 hi27)) :
    RecordedContractN plan E P 2 (site img 26) (site img 28)
      (atSnap s t) (atSnap s (out img t lo27 hi27)) := by
  intro u cur snap
  have part26 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 26) (site img 27)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step26 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 1, 0⟩) (l.code 26 (by decide)) (l.code 27 (by decide)) (word_continues 26 (by decide)) (word_noRaise 26 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v26,_,r26,a26,s26⟩ := step26 u cur snap
    have h26 := Recorded.noData (P := P) r26 det cur (op := listing.op 26)
      (l.code 26 (by decide)) (l.planAt 26 (by decide))
      (word_continues 26 (by decide)).ne (word_noRaise 26 (by decide)) rfl
    exact ⟨v26,r26,a26,(by dsimp only [atSnap]; exact s26),h26⟩
  obtain ⟨v26,r26,a26,s26,h26⟩ := part26 t u cur snap
  clear part26
  have part27 (a : StateSnap)
      (span27 : SpanAt P a.sp 16 8)
      (stack27 : stackOK a.sp 31)
      (perm27 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo27 hi27)) :
      RecordedContractN plan E P 1 (site img 27) (site img 28)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo27).setIfInBounds 30 hi27), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem27Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo27) (hi := hi27)
      ⟨1, 2, 30, 31, 29⟩ (l.code 27 (by decide)) (l.code 28 (by decide))
      (word_continues 27 (by decide)) (word_noRaise 27 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack27 rfl) perm27
    have mem27 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo27).setIfInBounds 30 hi27), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 27 (by decide)) det (l.code 27 (by decide))
      (word_continues 27 (by decide)) (word_noRaise 27 (by decide)) rfl
      (BitVec.add_zero a.sp) stack27 (by decide) span27 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo27 hi27),perm27⟩ mem27Timed
    obtain ⟨v27,r27,a27,s27,h27⟩ := mem27 u cur snap
    exact ⟨v27,r27,a27,s27,h27⟩
  obtain ⟨v27,r27,a27,s27,h27⟩ := part27 (after26 img t) span27 stack27 perm27 v26 a26 s26
  have run27 := r26.append r27
  have log27 := h26.append h27
  clear part27 r26 r27 h26 h27 a26 s26
  exact ⟨v27,run27,a27,s27,log27⟩

end path9

end CertiFFI.Card.Tests.Forget.Steps.forget
end
