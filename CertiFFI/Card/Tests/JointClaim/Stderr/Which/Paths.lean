/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Certify
public import CertiFFI.Card.Entry.CallSafety.Anywhere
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
namespace CertiFFI.Card.Tests.Stderr.Which
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  whichPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x890⟩

namespace Steps.which

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨0, 5, 0⟩
  | 1 => .adrp ⟨3, 7, 0⟩
  | 2 => .ldrU ⟨1, 506, 0, 0⟩
  | 3 => .ldrU ⟨1, 0, 0, 0⟩
  | 4 => .ret ⟨30⟩
  | 5 => .adrp ⟨3, 7, 0⟩
  | 6 => .ldrU ⟨1, 508, 0, 0⟩
  | 7 => .ldrU ⟨1, 0, 0, 0⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 9
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0x340000a0, 0xf00000e0, 0xf947e800, 0xf9400000, 0xd65f03c0, 0xf00000e0, 0xf947f000, 0xf9400000, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 2 then 8 else if i = 3 then 8 else if i = 6 then 8 else if i = 7 then 8 else 1
abbrev site (img : Image) := Layout.pc img.whichPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.whichPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).whichPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x890) (by decide +kernel) page low h (by decide +kernel)

end Steps.which

end CertiFFI.Card.Tests.Stderr.Which

namespace CertiFFI.Card.Tests.Stderr.Which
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

end CertiFFI.Card.Tests.Stderr.Which

namespace CertiFFI.Card.Tests.Stderr.Which.Steps.which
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


abbrev checkedWords : List Nat := [1, 2, 3, 5, 6, 7]

abbrev words_ok.words : List (BitVec 32) := [0xf00000e0, 0xf947e800, 0xf9400000, 0xf00000e0, 0xf947f000, 0xf9400000]

theorem words_ok.all : (words_ok.words.all (fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i) = true) ∧
    ([(0, 5, 5#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true) := by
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

theorem edges_ok : [(0, 5, 5#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true :=
  words_ok.all.2

theorem edge0 : Loop.edgeOK listing 0 5 5#19 = true :=
  List.all_eq_true.mp edges_ok (0, 5, 5#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds (AddressRelative.Adrp.operands (⟨3, 7, 0⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨3, 7, 0⟩)) (snapRegs (site img 5) (after0 img t).g (after0 img t).sp 0#4)), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after6 (img : Image) (t : StateSnap) (d6 : BitVec 64) : StateSnap :=
  (⟨(((after5 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d6)))), ((after5 img t)).sp, ((after5 img t)).fl, ((after5 img t)).V⟩ : StateSnap)

def after7 (img : Image) (t : StateSnap) (d6 : BitVec 64) (d7 : BitVec 64) : StateSnap :=
  (⟨(((after6 img t d6)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d7)))), ((after6 img t d6)).sp, ((after6 img t d6)).fl, ((after6 img t d6)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d6 : BitVec 64) (d7 : BitVec 64) : StateSnap := (after7 img t d6 d7)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d6 : BitVec 64) (d7 : BitVec 64)
    (guard0 : cbzIsZero 0 0 t.g = true)
    (span6 : SpanAt P ((baseOf ((after5 img t)).g ((after5 img t)).sp 0 + BitVec.ofInt 64 (4064))) 8 8)
    (perm6 : ReadOK s (after5 img t).V ((baseOf ((after5 img t)).g ((after5 img t)).sp 0 + BitVec.ofInt 64 (4064))) 8 d6)
    (span7 : SpanAt P ((baseOf ((after6 img t d6)).g ((after6 img t d6)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm7 : ReadOK s (after6 img t d6).V ((baseOf ((after6 img t d6)).g ((after6 img t d6)).sp 0 + BitVec.ofInt 64 (0))) 8 d7) :
    RecordedContractN plan E P 4 (site img 0) (site img 8)
      (atSnap s t) (atSnap s (out img t d6 d7)) := by
  intro u cur snap
  obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := t)
    l good det 0 5 ⟨0, 5, 0⟩ true rfl edge0 cur snap guard0
  have step5 := stepAdrpTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨3, 7, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v0 a0 s0
  have h5 := Recorded.noData (P := P) r5 det a0 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := r0.append r5
  have log5 := h0.append h5
  clear step5 r0 r5 h0 h5 a0 s0
  have mem6Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after5 img t)).g) (sp := ((after5 img t)).sp) (fl := ((after5 img t)).fl) (V := ((after5 img t)).V)
    (b := ((baseOf ((after5 img t)).g ((after5 img t)).sp 0 + BitVec.ofInt 64 (4064)))) ⟨1,508,0,0⟩ (d6)
    ((l).code 6 (by decide)) ((l).code 7 (by decide))
    (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm6) (beq_iff_eq.mpr (span6).aligned)
  have mem6 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after5 img t)) (z := (after6 img t d6)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (4064)) (b := ((baseOf ((after5 img t)).g ((after5 img t)).sp 0 + BitVec.ofInt 64 (4064))))
    ((l).planAt 6 (by decide)) (det) ((l).code 6 (by decide))
    (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span6) ⟨rfl,(d6),(perm6)⟩ mem6Timed
  obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 v5 a5 s5
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear mem6Timed mem6 run5 r6 log5 h6 a5 s5
  have mem7Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after6 img t d6)).g) (sp := ((after6 img t d6)).sp) (fl := ((after6 img t d6)).fl) (V := ((after6 img t d6)).V)
    (b := ((baseOf ((after6 img t d6)).g ((after6 img t d6)).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,0⟩ (d7)
    ((l).code 7 (by decide)) ((l).code 8 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm7) (beq_iff_eq.mpr (span7).aligned)
  have mem7 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after6 img t d6)) (z := (after7 img t d6 d7)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after6 img t d6)).g ((after6 img t d6)).sp 0 + BitVec.ofInt 64 (0))))
    ((l).planAt 7 (by decide)) (det) ((l).code 7 (by decide))
    (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span7) ⟨rfl,(d7),(perm7)⟩ mem7Timed
  obtain ⟨v7,r7,a7,s7,h7⟩ := mem7 v6 a6 s6
  have run7 := run6.append r7
  have log7 := log6.append h7
  clear mem7Timed mem7 run6 r7 log6 h7 a6 s6
  exact ⟨v7,run7,a7,s7,log7⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds (AddressRelative.Adrp.operands (⟨3, 7, 0⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨3, 7, 0⟩)) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) (d2 : BitVec 64) : StateSnap :=
  (⟨(((after1 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d2)))), ((after1 img t)).sp, ((after1 img t)).fl, ((after1 img t)).V⟩ : StateSnap)

def after3 (img : Image) (t : StateSnap) (d2 : BitVec 64) (d3 : BitVec 64) : StateSnap :=
  (⟨(((after2 img t d2)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d3)))), ((after2 img t d2)).sp, ((after2 img t d2)).fl, ((after2 img t d2)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d2 : BitVec 64) (d3 : BitVec 64) : StateSnap := (after3 img t d2 d3)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d2 : BitVec 64) (d3 : BitVec 64)
    (guard0 : cbzIsZero 0 0 t.g = false)
    (span2 : SpanAt P ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + BitVec.ofInt 64 (4048))) 8 8)
    (perm2 : ReadOK s (after1 img t).V ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + BitVec.ofInt 64 (4048))) 8 d2)
    (span3 : SpanAt P ((baseOf ((after2 img t d2)).g ((after2 img t d2)).sp 0 + BitVec.ofInt 64 (0))) 8 8)
    (perm3 : ReadOK s (after2 img t d2).V ((baseOf ((after2 img t d2)).g ((after2 img t d2)).sp 0 + BitVec.ofInt 64 (0))) 8 d3) :
    RecordedContractN plan E P 4 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t d2 d3)) := by
  intro u cur snap
  obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := t)
    l good det 0 5 ⟨0, 5, 0⟩ false rfl edge0 cur snap guard0
  have step1 := stepAdrpTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨3, 7, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear step1 r0 r1 h0 h1 a0 s0
  have mem2Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after1 img t)).g) (sp := ((after1 img t)).sp) (fl := ((after1 img t)).fl) (V := ((after1 img t)).V)
    (b := ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + BitVec.ofInt 64 (4048)))) ⟨1,506,0,0⟩ (d2)
    ((l).code 2 (by decide)) ((l).code 3 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm2) (beq_iff_eq.mpr (span2).aligned)
  have mem2 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after1 img t)) (z := (after2 img t d2)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (4048)) (b := ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + BitVec.ofInt 64 (4048))))
    ((l).planAt 2 (by decide)) (det) ((l).code 2 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span2) ⟨rfl,(d2),(perm2)⟩ mem2Timed
  obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear mem2Timed mem2 run1 r2 log1 h2 a1 s1
  have mem3Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after2 img t d2)).g) (sp := ((after2 img t d2)).sp) (fl := ((after2 img t d2)).fl) (V := ((after2 img t d2)).V)
    (b := ((baseOf ((after2 img t d2)).g ((after2 img t d2)).sp 0 + BitVec.ofInt 64 (0)))) ⟨1,0,0,0⟩ (d3)
    ((l).code 3 (by decide)) ((l).code 4 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm3) (beq_iff_eq.mpr (span3).aligned)
  have mem3 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after2 img t d2)) (z := (after3 img t d2 d3)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after2 img t d2)).g ((after2 img t d2)).sp 0 + BitVec.ofInt 64 (0))))
    ((l).planAt 3 (by decide)) (det) ((l).code 3 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span3) ⟨rfl,(d3),(perm3)⟩ mem3Timed
  obtain ⟨v3,r3,a3,s3,h3⟩ := mem3 v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear mem3Timed mem3 run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end path1

end CertiFFI.Card.Tests.Stderr.Which.Steps.which
end
