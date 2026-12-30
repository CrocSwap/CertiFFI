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
namespace CertiFFI.Card.Tests.SecondPiece
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  second_piecePC : BitVec 64

def image : Image := ⟨0x10000830⟩

namespace Steps.second_piece

def ops : Nat → Listing.Op
  | 0 => .strbU ⟨0, 1, 31⟩
  | 1 => .ldrU ⟨1, 3, 0, 2⟩
  | 2 => .cbz ⟨1, 4, 2⟩
  | 3 => .ldrU ⟨1, 2, 0, 0⟩
  | 4 => .ldrbU ⟨0, 0, 0⟩
  | 5 => .strbU ⟨0, 1, 0⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0x3900003f, 0xf9400c02, 0xb4000082, 0xf9400800, 0x39400000, 0x39000020, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 1 then 8 else if i = 3 then 8 else 1
abbrev site (img : Image) := Layout.pc img.second_piecePC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.second_piecePC listing width

def accessPlan := Layout.plan (fun _ => image.second_piecePC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.second_piecePC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.second_piece

end CertiFFI.Card.Tests.SecondPiece

namespace CertiFFI.Card.Tests.SecondPiece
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

end CertiFFI.Card.Tests.SecondPiece

namespace CertiFFI.Card.Tests.SecondPiece.Steps.second_piece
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

abbrev words_ok.words : List (BitVec 32) := [0x3900003f, 0xf9400c02, 0xf9400800, 0x39400000, 0x39000020]

theorem words_ok.all : (words_ok.words.all (fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i) = true) ∧
    ([(2, 6, 4#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true) := by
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

theorem edges_ok : [(2, 6, 4#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true :=
  words_ok.all.2

theorem edge2 : Loop.edgeOK listing 2 6 4#19 = true :=
  List.all_eq_true.mp edges_ok (2, 6, 4#19) (by decide)

namespace after0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  (⟨(t).g, (t).sp, (t).fl, patch (t).V (((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr (t).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after1 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  (⟨(((after0 img t)).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), ((after0 img t)).sp, ((after0 img t)).fl, ((after0 img t)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap := (after1 img t d1)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d1 : BitVec 64)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0))) 1 1)
    (perm0 : WriteNormalOK E s ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0))) 1)
    (span1 : SpanAt P ((baseOf ((after0 img t)).g ((after0 img t)).sp 0 + BitVec.ofInt 64 (24))) 8 8)
    (perm1 : ReadOK s (after0 img t).V ((baseOf ((after0 img t)).g ((after0 img t)).sp 0 + BitVec.ofInt 64 (24))) 8 d1) :
    RecordedContractN plan E P 2 (site img 0) (site img 2)
      (atSnap s t) (atSnap s (out img t d1)) := by
  intro u cur snap
  have mem0Timed := stepStrbUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0)))) ⟨0,1,31⟩
    ((l).code 0 (by decide)) ((l).code 1 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (rfl) (fun h => absurd h (by decide)) (perm0).toWriteOK
  have mem0 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after0 img t )) (rn := 1) (ix := none) (wr := true)
    (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0))))
    ((l).planAt 0 (by decide)) (det) ((l).code 0 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span0) (perm0) mem0Timed
  obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
  clear mem0Timed mem0
  have mem1Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after0 img t)).g) (sp := ((after0 img t)).sp) (fl := ((after0 img t)).fl) (V := ((after0 img t)).V)
    (b := ((baseOf ((after0 img t)).g ((after0 img t)).sp 0 + BitVec.ofInt 64 (24)))) ⟨1,3,0,2⟩ (d1)
    ((l).code 1 (by decide)) ((l).code 2 (by decide))
    (word_continues 1 (by decide)) (word_noRaise 1 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm1) (beq_iff_eq.mpr (span1).aligned)
  have mem1 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after0 img t)) (z := (after1 img t d1)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (24)) (b := ((baseOf ((after0 img t)).g ((after0 img t)).sp 0 + BitVec.ofInt 64 (24))))
    ((l).planAt 1 (by decide)) (det) ((l).code 1 (by decide))
    (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span1) ⟨rfl,(d1),(perm1)⟩ mem1Timed
  obtain ⟨v1,r1,a1,s1,h1⟩ := mem1 v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear mem1Timed mem1 r0 r1 h0 h1 a0 s0
  exact ⟨v1,run1,a1,s1,log1⟩

end after0

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  (⟨(t).g, (t).sp, (t).fl, patch (t).V (((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr (t).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after1 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  (⟨(((after0 img t)).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), ((after0 img t)).sp, ((after0 img t)).fl, ((after0 img t)).V⟩ : StateSnap)

def after2 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  { (after1 img t d1) with fl := none }

def out (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap := (after2 img t d1)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d1 : BitVec 64)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0))) 1 1)
    (perm0 : WriteNormalOK E s ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0))) 1)
    (span1 : SpanAt P ((baseOf ((after0 img t)).g ((after0 img t)).sp 0 + BitVec.ofInt 64 (24))) 8 8)
    (perm1 : ReadOK s (after0 img t).V ((baseOf ((after0 img t)).g ((after0 img t)).sp 0 + BitVec.ofInt 64 (24))) 8 d1)
    (guard2 : cbzIsZero 1 2 (after1 img t d1).g = true) :
    RecordedContractN plan E P 3 (site img 0) (site img 6)
      (atSnap s t) (atSnap s (out img t d1)) := by
  intro u cur snap
  obtain ⟨v1,r1,a1,s1,h1⟩ := after0.body l good det s P t d1 span0 perm0 span1 perm1 u cur snap
  obtain ⟨v2,r2,a2,s2,h2⟩ := Loop.guardStep (P := P) (s := s) (t := (after1 img t d1))
    l good det 2 6 ⟨1, 4, 2⟩ true rfl edge2 a1 s1 guard2
  have run2 := r1.append r2
  have log2 := h1.append h2
  clear r1 r2 h1 h2 a1 s1
  exact ⟨v2,run2,a2,s2,log2⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  (⟨(t).g, (t).sp, (t).fl, patch (t).V (((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr (t).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after1 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  (⟨(((after0 img t)).g.setIfInBounds 2 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), ((after0 img t)).sp, ((after0 img t)).fl, ((after0 img t)).V⟩ : StateSnap)

def after2 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  { (after1 img t d1) with fl := none }

def after3 (img : Image) (t : StateSnap) (d1 : BitVec 64) (d3 : BitVec 64) : StateSnap :=
  (⟨(((after2 img t d1)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d3)))), ((after2 img t d1)).sp, ((after2 img t d1)).fl, ((after2 img t d1)).V⟩ : StateSnap)

def after4 (img : Image) (t : StateSnap) (d1 : BitVec 64) (d3 : BitVec 64) (d4 : BitVec 8) : StateSnap :=
  (⟨(((after3 img t d1 d3)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d4)))), ((after3 img t d1 d3)).sp, ((after3 img t d1 d3)).fl, ((after3 img t d1 d3)).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d1 : BitVec 64) (d3 : BitVec 64) (d4 : BitVec 8) : StateSnap :=
  (⟨((after4 img t d1 d3 d4)).g, ((after4 img t d1 d3 d4)).sp, ((after4 img t d1 d3 d4)).fl, patch ((after4 img t d1 d3 d4)).V (((baseOf ((after4 img t d1 d3 d4)).g ((after4 img t d1 d3 d4)).sp 1 + BitVec.ofInt 64 (0)))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 0 (IsaWitness.Release.Export.KitL1.onGpr ((after4 img t d1 d3 d4)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d1 : BitVec 64) (d3 : BitVec 64) (d4 : BitVec 8) : StateSnap := (after5 img t d1 d3 d4)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d1 : BitVec 64) (d3 : BitVec 64) (d4 : BitVec 8)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0))) 1 1)
    (perm0 : WriteNormalOK E s ((baseOf (t).g (t).sp 1 + BitVec.ofInt 64 (0))) 1)
    (span1 : SpanAt P ((baseOf ((after0 img t)).g ((after0 img t)).sp 0 + BitVec.ofInt 64 (24))) 8 8)
    (perm1 : ReadOK s (after0 img t).V ((baseOf ((after0 img t)).g ((after0 img t)).sp 0 + BitVec.ofInt 64 (24))) 8 d1)
    (guard2 : cbzIsZero 1 2 (after1 img t d1).g = false)
    (span3 : SpanAt P ((baseOf ((after2 img t d1)).g ((after2 img t d1)).sp 0 + BitVec.ofInt 64 (16))) 8 8)
    (perm3 : ReadOK s (after2 img t d1).V ((baseOf ((after2 img t d1)).g ((after2 img t d1)).sp 0 + BitVec.ofInt 64 (16))) 8 d3)
    (span4 : SpanAt P ((baseOf ((after3 img t d1 d3)).g ((after3 img t d1 d3)).sp 0 + BitVec.ofInt 64 (0))) 1 1)
    (perm4 : ReadOK s (after3 img t d1 d3).V ((baseOf ((after3 img t d1 d3)).g ((after3 img t d1 d3)).sp 0 + BitVec.ofInt 64 (0))) 1 d4)
    (span5 : SpanAt P ((baseOf ((after4 img t d1 d3 d4)).g ((after4 img t d1 d3 d4)).sp 1 + BitVec.ofInt 64 (0))) 1 1)
    (perm5 : WriteNormalOK E s ((baseOf ((after4 img t d1 d3 d4)).g ((after4 img t d1 d3 d4)).sp 1 + BitVec.ofInt 64 (0))) 1) :
    RecordedContractN plan E P 6 (site img 0) (site img 6)
      (atSnap s t) (atSnap s (out img t d1 d3 d4)) := by
  intro u cur snap
  obtain ⟨v1,r1,a1,s1,h1⟩ := after0.body l good det s P t d1 span0 perm0 span1 perm1 u cur snap
  obtain ⟨v2,r2,a2,s2,h2⟩ := Loop.guardStep (P := P) (s := s) (t := (after1 img t d1))
    l good det 2 6 ⟨1, 4, 2⟩ false rfl edge2 a1 s1 guard2
  have run2 := r1.append r2
  have log2 := h1.append h2
  clear r1 r2 h1 h2 a1 s1
  have mem3Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after2 img t d1)).g) (sp := ((after2 img t d1)).sp) (fl := ((after2 img t d1)).fl) (V := ((after2 img t d1)).V)
    (b := ((baseOf ((after2 img t d1)).g ((after2 img t d1)).sp 0 + BitVec.ofInt 64 (16)))) ⟨1,2,0,0⟩ (d3)
    ((l).code 3 (by decide)) ((l).code 4 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm3) (beq_iff_eq.mpr (span3).aligned)
  have mem3 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after2 img t d1)) (z := (after3 img t d1 d3)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (16)) (b := ((baseOf ((after2 img t d1)).g ((after2 img t d1)).sp 0 + BitVec.ofInt 64 (16))))
    ((l).planAt 3 (by decide)) (det) ((l).code 3 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span3) ⟨rfl,(d3),(perm3)⟩ mem3Timed
  obtain ⟨v3,r3,a3,s3,h3⟩ := mem3 v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear mem3Timed mem3 run2 r3 log2 h3 a2 s2
  have mem4Timed := stepLdrbUTimed (good) (det) (s₀ := s)
    (g := ((after3 img t d1 d3)).g) (sp := ((after3 img t d1 d3)).sp) (fl := ((after3 img t d1 d3)).fl) (V := ((after3 img t d1 d3)).V)
    (b := ((baseOf ((after3 img t d1 d3)).g ((after3 img t d1 d3)).sp 0 + BitVec.ofInt 64 (0)))) ⟨0,0,0⟩ (d4)
    ((l).code 4 (by decide)) ((l).code 5 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (perm4)
  have mem4 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after3 img t d1 d3)) (z := (after4 img t d1 d3 d4)) (rn := 0) (ix := none) (wr := false)
    (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after3 img t d1 d3)).g ((after3 img t d1 d3)).sp 0 + BitVec.ofInt 64 (0))))
    ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
    (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
  obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 v3 a3 s3
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear mem4Timed mem4 run3 r4 log3 h4 a3 s3
  have mem5Timed := stepStrbUTimed (good) (det) (s₀ := s)
    (g := ((after4 img t d1 d3 d4)).g) (sp := ((after4 img t d1 d3 d4)).sp) (fl := ((after4 img t d1 d3 d4)).fl) (V := ((after4 img t d1 d3 d4)).V)
    (b := ((baseOf ((after4 img t d1 d3 d4)).g ((after4 img t d1 d3 d4)).sp 1 + BitVec.ofInt 64 (0)))) ⟨0,1,0⟩
    ((l).code 5 (by decide)) ((l).code 6 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (rfl) (fun h => absurd h (by decide)) (perm5).toWriteOK
  have mem5 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after4 img t d1 d3 d4)) (z := (after5 img t d1 d3 d4)) (rn := 1) (ix := none) (wr := true)
    (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after4 img t d1 d3 d4)).g ((after4 img t d1 d3 d4)).sp 1 + BitVec.ofInt 64 (0))))
    ((l).planAt 5 (by decide)) (det) ((l).code 5 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span5) (perm5) mem5Timed
  obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear mem5Timed mem5 run4 r5 log4 h5 a4 s4
  exact ⟨v5,run5,a5,s5,log5⟩

end path1

end CertiFFI.Card.Tests.SecondPiece.Steps.second_piece
end
