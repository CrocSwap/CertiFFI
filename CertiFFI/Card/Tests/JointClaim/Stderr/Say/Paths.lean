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
namespace CertiFFI.Card.Tests.Stderr.Say
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  sayPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x870⟩

namespace Steps.say

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨3, 7, 4⟩
  | 1 => .ldrU ⟨1, 506, 4, 4⟩
  | 2 => .orr ⟨0, 0, 0, 0, 31, 3⟩
  | 3 => .adrp ⟨0, 0, 2⟩
  | 4 => .movz ⟨0, 0, 2, 1⟩
  | 5 => .addImm ⟨1, 2, 2, 2392, 0⟩
  | 6 => .ldrU ⟨1, 0, 4, 0⟩
  | _ => .jump 67108789

def listing : Listing.Text where
  entry := 0
  count := 8
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xf00000e4, 0xf947e884, 0x2a0003e3, 0x90000002, 0x52800041, 0x91256042, 0xf9400080, 0x17ffffb5] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 1 then 8 else if i = 6 then 8 else 1
abbrev site (img : Image) := Layout.pc img.sayPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.sayPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).sayPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x870) (by decide +kernel) page low h (by decide +kernel)

end Steps.say

end CertiFFI.Card.Tests.Stderr.Say

namespace CertiFFI.Card.Tests.Stderr.Say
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

end CertiFFI.Card.Tests.Stderr.Say

namespace CertiFFI.Card.Tests.Stderr.Say.Steps.say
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 4, 5, 6]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

namespace path0
def after0 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (AddressRelative.Adrp.operands (⟨3, 7, 4⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨3, 7, 4⟩)) (snapRegs (site img 0) t.g t.sp 0#4)), t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  (⟨(((after0 img t)).g.setIfInBounds 4 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), ((after0 img t)).sp, ((after0 img t)).fl, ((after0 img t)).V⟩ : StateSnap)

def after2 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  ⟨(after1 img t d1).g.setIfInBounds (LogicalShift.Orr.operands (⟨0, 0, 0, 0, 31, 3⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨0, 0, 0, 0, 31, 3⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after1 img t d1).g)).1, (after1 img t d1).sp, (after1 img t d1).fl, (after1 img t d1).V⟩

def after3 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  ⟨(after2 img t d1).g.setIfInBounds (AddressRelative.Adrp.operands (⟨0, 0, 2⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨0, 0, 2⟩)) (snapRegs (site img 3) (after2 img t d1).g (after2 img t d1).sp 0#4)), (after2 img t d1).sp, (after2 img t d1).fl, (after2 img t d1).V⟩

def after4 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  ⟨(after3 img t d1).g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 2, 1⟩ : MoveWide.Fields) (after3 img t d1).g), (after3 img t d1).sp, (after3 img t d1).fl, (after3 img t d1).V⟩

def after5 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  ⟨(after4 img t d1).g.setIfInBounds 2 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 2, 2, 2392, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) (after4 img t d1).g (after4 img t d1).sp 0#4)).1, (after4 img t d1).sp, (after4 img t d1).fl, (after4 img t d1).V⟩

def after6 (img : Image) (t : StateSnap) (d1 : BitVec 64) (d6 : BitVec 64) : StateSnap :=
  (⟨(((after5 img t d1)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d6)))), ((after5 img t d1)).sp, ((after5 img t d1)).fl, ((after5 img t d1)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d1 : BitVec 64) (d6 : BitVec 64) : StateSnap := (after6 img t d1 d6)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d1 : BitVec 64) (d6 : BitVec 64)
    (span1 : SpanAt P ((baseOf ((after0 img t)).g ((after0 img t)).sp 4 + BitVec.ofInt 64 (4048))) 8 8)
    (perm1 : ReadOK s (after0 img t).V ((baseOf ((after0 img t)).g ((after0 img t)).sp 4 + BitVec.ofInt 64 (4048))) 8 d1)
    (span6 : SpanAt P ((baseOf ((after5 img t d1)).g ((after5 img t d1)).sp 4 + BitVec.ofInt 64 (0))) 8 8)
    (perm6 : ReadOK s (after5 img t d1).V ((baseOf ((after5 img t d1)).g ((after5 img t d1)).sp 4 + BitVec.ofInt 64 (0))) 8 d6) :
    RecordedContractN plan E P 7 (site img 0) (site img 7)
      (atSnap s t) (atSnap s (out img t d1 d6)) := by
  intro u cur snap
  have step0 := stepAdrpTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨3, 7, 4⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  have mem1Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after0 img t)).g) (sp := ((after0 img t)).sp) (fl := ((after0 img t)).fl) (V := ((after0 img t)).V)
    (b := ((baseOf ((after0 img t)).g ((after0 img t)).sp 4 + BitVec.ofInt 64 (4048)))) ⟨1,506,4,4⟩ (d1)
    ((l).code 1 (by decide)) ((l).code 2 (by decide))
    (word_continues 1 (by decide)) (word_noRaise 1 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm1) (beq_iff_eq.mpr (span1).aligned)
  have mem1 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after0 img t)) (z := (after1 img t d1)) (rn := 4) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (4048)) (b := ((baseOf ((after0 img t)).g ((after0 img t)).sp 4 + BitVec.ofInt 64 (4048))))
    ((l).planAt 1 (by decide)) (det) ((l).code 1 (by decide))
    (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span1) ⟨rfl,(d1),(perm1)⟩ mem1Timed
  obtain ⟨v1,r1,a1,s1,h1⟩ := mem1 v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear mem1Timed mem1 r0 r1 h0 h1 a0 s0
  have step2 := stepOrrTimed good det (s₀ := s) (g := (after1 img t d1).g)
    (sp := (after1 img t d1).sp) (fl := (after1 img t d1).fl) (V := (after1 img t d1).V) (⟨0, 0, 0, 0, 31, 3⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear step2 run1 r2 log1 h2 a1 s1
  have step3 := stepAdrpTimed good det (s₀ := s) (g := (after2 img t d1).g)
    (sp := (after2 img t d1).sp) (fl := (after2 img t d1).fl) (V := (after2 img t d1).V) (⟨0, 0, 2⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v3,_,r3,a3,s3⟩ := step3 v2 a2 s2
  have h3 := Recorded.noData (P := P) r3 det a2 (op := listing.op 3)
    (l.code 3 (by decide)) (l.planAt 3 (by decide))
    (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear step3 run2 r3 log2 h3 a2 s2
  have step4 := stepMovzTimed good det (s₀ := s) (g := (after3 img t d1).g)
    (sp := (after3 img t d1).sp) (fl := (after3 img t d1).fl) (V := (after3 img t d1).V) (⟨0, 0, 2, 1⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v4,_,r4,a4,s4⟩ := step4 v3 a3 s3
  have h4 := Recorded.noData (P := P) r4 det a3 (op := listing.op 4)
    (l.code 4 (by decide)) (l.planAt 4 (by decide))
    (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear step4 run3 r4 log3 h4 a3 s3
  have step5 := stepAddGprTimed good det (s₀ := s) (g := (after4 img t d1).g)
    (sp := (after4 img t d1).sp) (fl := (after4 img t d1).fl) (V := (after4 img t d1).V) (⟨1, 2, 2, 2392, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v5,_,r5,a5,s5⟩ := step5 v4 a4 s4
  have h5 := Recorded.noData (P := P) r5 det a4 (op := listing.op 5)
    (l.code 5 (by decide)) (l.planAt 5 (by decide))
    (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear step5 run4 r5 log4 h5 a4 s4
  have mem6Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after5 img t d1)).g) (sp := ((after5 img t d1)).sp) (fl := ((after5 img t d1)).fl) (V := ((after5 img t d1)).V)
    (b := ((baseOf ((after5 img t d1)).g ((after5 img t d1)).sp 4 + BitVec.ofInt 64 (0)))) ⟨1,0,4,0⟩ (d6)
    ((l).code 6 (by decide)) ((l).code 7 (by decide))
    (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm6) (beq_iff_eq.mpr (span6).aligned)
  have mem6 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after5 img t d1)) (z := (after6 img t d1 d6)) (rn := 4) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after5 img t d1)).g ((after5 img t d1)).sp 4 + BitVec.ofInt 64 (0))))
    ((l).planAt 6 (by decide)) (det) ((l).code 6 (by decide))
    (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span6) ⟨rfl,(d6),(perm6)⟩ mem6Timed
  obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 v5 a5 s5
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear mem6Timed mem6 run5 r6 log5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path0

end CertiFFI.Card.Tests.Stderr.Say.Steps.say
end
