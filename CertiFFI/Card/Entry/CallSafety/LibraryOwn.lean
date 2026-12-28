/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LibraryByHand
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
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
public import CertiFFI.Card.Entry.CallSafety.SavePair
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Entry.CallSafety.CompareValue
import OSWitness.Standard.V1CallLinuxDefs   -- `v1QuietK`

/-! A small `memcpy` and `memset` of our own, at any address, with the proof that they meet the assumption `AssumedAt` for every `n`. They are for the EXAMPLE of a
proof by hand: put these instructions into the machine of your start state, at the address in the BL, and the assumption is a theorem there
(`memcpyAssumed`, `memsetAssumed`). That shows that your premises can hold together. It says nothing about the `memcpy` of a real program.

The two parts `Steps` were written by tools/open_door/paths.py for these instructions; one byte in each round, from the last to the first:
  copyAll:  cbz x2, 1f;  sub x2, x2, #1;  ldrb w3, [x1, x2];  strb w3, [x0, x2];  b copyAll;  1: ret
  fillAll:  cbz x2, 1f;  sub x2, x2, #1;  strb w1, [x0, x2];  b fillAll;  1: ret -/
open IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen (data_b)
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.copyAll
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  copyAllPC : BitVec 64


namespace Steps.copyAll

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨1, 5, 2⟩
  | 1 => .subImm ⟨1, 2, 2, 1, 0⟩
  | 2 => .ldrbReg ⟨2, 3, 0, 1, 3⟩
  | 3 => .strbReg ⟨2, 3, 0, 0, 3⟩
  | 4 => .jump 67108860
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 6
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xb40000a2, 0xd1000442, 0x38626823, 0x38226803, 0x17fffffc, 0xd65f03c0] := by
  decide +kernel

def width (_ : Nat) : Nat := 1
abbrev site (img : Image) := Layout.pc img.copyAllPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.copyAllPC listing width

end Steps.copyAll

end CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.copyAll

namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.copyAll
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

end CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.copyAll

namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.copyAll.Steps.copyAll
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


abbrev checkedWords : List Nat := [1, 2, 3, 4]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edge0 : Loop.edgeOK listing 0 5 5#19 = true := by
  decide +kernel

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after0 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : cbzIsZero 1 2 t.g = true) :
    RecordedContractN plan E P 1 (site img 0) (site img 5)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := t)
    l good det 0 5 ⟨1, 5, 2⟩ true rfl (by decide +kernel) cur snap guard0
  exact ⟨v0,r0,a0,s0,h0⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 2 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 2, 2, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) (d2 : BitVec 8) : StateSnap :=
  (⟨(((after1 img t)).g.setIfInBounds 3 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d2)))), ((after1 img t)).sp, ((after1 img t)).fl, ((after1 img t)).V⟩ : StateSnap)

def after3 (img : Image) (t : StateSnap) (d2 : BitVec 8) : StateSnap :=
  (⟨((after2 img t d2)).g, ((after2 img t d2)).sp, ((after2 img t d2)).fl, patch ((after2 img t d2)).V (((baseOf ((after2 img t d2)).g ((after2 img t d2)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after2 img t d2)).g))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 3 (IsaWitness.Release.Export.KitL1.onGpr ((after2 img t d2)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after4 (img : Image) (t : StateSnap) (d2 : BitVec 8) : StateSnap :=
  { (after3 img t d2) with fl := none }

def out (img : Image) (t : StateSnap) (d2 : BitVec 8) : StateSnap := (after4 img t d2)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d2 : BitVec 8)
    (guard0 : cbzIsZero 1 2 t.g = false)
    (span2 : SpanAt P ((baseOf ((after1 img t)).g ((after1 img t)).sp 1 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after1 img t)).g)) 1 1)
    (perm2 : ReadOK s (after1 img t).V ((baseOf ((after1 img t)).g ((after1 img t)).sp 1 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after1 img t)).g)) 1 d2)
    (span3 : SpanAt P ((baseOf ((after2 img t d2)).g ((after2 img t d2)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after2 img t d2)).g)) 1 1)
    (perm3 : WriteNormalOK E s ((baseOf ((after2 img t d2)).g ((after2 img t d2)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after2 img t d2)).g)) 1) :
    RecordedContractN plan E P 5 (site img 0) (site img 0)
      (atSnap s t) (atSnap s (out img t d2)) := by
  intro u cur snap
  obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := t)
    l good det 0 5 ⟨1, 5, 2⟩ false rfl edge0 cur snap guard0
  have step1 := stepSubGprTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨1, 2, 2, 1, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have mem2Timed := stepLdrbRegTimed (good) (det) (s₀ := s)
    (g := ((after1 img t)).g) (sp := ((after1 img t)).sp) (fl := ((after1 img t)).fl) (V := ((after1 img t)).V)
    (b := ((baseOf ((after1 img t)).g ((after1 img t)).sp 1 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after1 img t)).g))) ⟨2,3,0,1,3⟩ (d2)
    ((l).code 2 (by decide)) ((l).code 3 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) rfl rfl (by decide) (by decide) (rfl) (perm2)
  have mem2 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after1 img t)) (z := (after2 img t d2)) (rn := 1) (ix := some 2) (wr := false)
    (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after1 img t)).g ((after1 img t)).sp 1 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after1 img t)).g)))
    ((l).planAt 2 (by decide)) (det) ((l).code 2 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span2) ⟨rfl,(d2),(perm2)⟩ mem2Timed
  obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 v1 a1 s1
  have mem3Timed := stepStrbRegTimed (good) (det) (s₀ := s)
    (g := ((after2 img t d2)).g) (sp := ((after2 img t d2)).sp) (fl := ((after2 img t d2)).fl) (V := ((after2 img t d2)).V)
    (b := ((baseOf ((after2 img t d2)).g ((after2 img t d2)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after2 img t d2)).g))) ⟨2,3,0,0,3⟩
    ((l).code 3 (by decide)) ((l).code 4 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) rfl rfl (by decide) (by decide) (rfl) (perm3).toWriteOK
  have mem3 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after2 img t d2)) (z := (after3 img t d2)) (rn := 0) (ix := some 2) (wr := true)
    (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after2 img t d2)).g ((after2 img t d2)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after2 img t d2)).g)))
    ((l).planAt 3 (by decide)) (det) ((l).code 3 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span3) (perm3) mem3Timed
  obtain ⟨v3,r3,a3,s3,h3⟩ := mem3 v2 a2 s2
  have eq4 : Table.destination (Layout.pc (img.copyAllPC) listing 4) 67108860 = Layout.pc (img.copyAllPC) listing 0 :=
    jump_taken_eq (img.copyAllPC) listing.entry 4 0 67108860 (by decide +kernel)
  obtain ⟨v4,r4,a4,s4,h4⟩ := Recorded.jump (P := P) good det 67108860
    (l.code 4 (by decide)) (l.code 0 (by decide)) (l.planAt 4 (by decide))
    (word_continues 4 (by decide)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [eq4]; have := good.low _ _ (l.code 0 (by decide)); omega)
    eq4 a3 s3
  exact ⟨v4,((((r0.append r1).append r2).append r3).append r4),a4,s4,((((h0.append h1).append h2).append h3).append h4)⟩

end path1

end CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.copyAll.Steps.copyAll

namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.fillAll
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  fillAllPC : BitVec 64


namespace Steps.fillAll

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨1, 4, 2⟩
  | 1 => .subImm ⟨1, 2, 2, 1, 0⟩
  | 2 => .strbReg ⟨2, 3, 0, 0, 1⟩
  | 3 => .jump 67108861
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 5
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xb4000082, 0xd1000442, 0x38226801, 0x17fffffd, 0xd65f03c0] := by
  decide +kernel

def width (_ : Nat) : Nat := 1
abbrev site (img : Image) := Layout.pc img.fillAllPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.fillAllPC listing width

end Steps.fillAll

end CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.fillAll

namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.fillAll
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

end CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.fillAll

namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.fillAll.Steps.fillAll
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


abbrev checkedWords : List Nat := [1, 2, 3]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edge0 : Loop.edgeOK listing 0 4 4#19 = true := by
  decide +kernel

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after0 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : cbzIsZero 1 2 t.g = true) :
    RecordedContractN plan E P 1 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := t)
    l good det 0 4 ⟨1, 4, 2⟩ true rfl (by decide +kernel) cur snap guard0
  exact ⟨v0,r0,a0,s0,h0⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 2 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 2, 2, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  (⟨((after1 img t)).g, ((after1 img t)).sp, ((after1 img t)).fl, patch ((after1 img t)).V (((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after1 img t)).g))) 1 (fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 1 (IsaWitness.Release.Export.KitL1.onGpr ((after1 img t)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  { (after2 img t) with fl := none }

def out (img : Image) (t : StateSnap) : StateSnap := (after3 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : cbzIsZero 1 2 t.g = false)
    (span2 : SpanAt P ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after1 img t)).g)) 1 1)
    (perm2 : WriteNormalOK E s ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after1 img t)).g)) 1) :
    RecordedContractN plan E P 4 (site img 0) (site img 0)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := t)
    l good det 0 4 ⟨1, 4, 2⟩ false rfl edge0 cur snap guard0
  have step1 := stepSubGprTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨1, 2, 2, 1, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have mem2Timed := stepStrbRegTimed (good) (det) (s₀ := s)
    (g := ((after1 img t)).g) (sp := ((after1 img t)).sp) (fl := ((after1 img t)).fl) (V := ((after1 img t)).V)
    (b := ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after1 img t)).g))) ⟨2,3,0,0,1⟩
    ((l).code 2 (by decide)) ((l).code 3 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) rfl rfl (by decide) (by decide) (rfl) (perm2).toWriteOK
  have mem2 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after1 img t)) (z := (after2 img t )) (rn := 0) (ix := some 2) (wr := true)
    (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + IsaWitness.Release.Export.KitL1.rd64G 2 ((after1 img t)).g)))
    ((l).planAt 2 (by decide)) (det) ((l).code 2 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span2) (perm2) mem2Timed
  obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 v1 a1 s1
  have eq3 : Table.destination (Layout.pc (img.fillAllPC) listing 3) 67108861 = Layout.pc (img.fillAllPC) listing 0 :=
    jump_taken_eq (img.fillAllPC) listing.entry 3 0 67108861 (by decide +kernel)
  obtain ⟨v3,r3,a3,s3,h3⟩ := Recorded.jump (P := P) good det 67108861
    (l.code 3 (by decide)) (l.code 0 (by decide)) (l.planAt 3 (by decide))
    (word_continues 3 (by decide)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [eq3]; have := good.low _ _ (l.code 0 (by decide)); omega)
    eq3 a2 s2
  exact ⟨v3,(((r0.append r1).append r2).append r3),a3,s3,(((h0.append h1).append h2).append h3)⟩

end path1

end CertiFFI.Card.Entry.CallSafety.Claim.Library.Own.fillAll.Steps.fillAll

namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.Own
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open OSWitness.Linux (LinuxK)
open OSWitness.Standard.SealStep (PathOf)
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen (data_b)
set_option autoImplicit false
set_option maxRecDepth 16000

/-- The instructions of our memcpy, at the address `pc`. -/
def memcpyCode (pc : BitVec 64) : Code := ⟨pc, copyAll.Steps.copyAll.listing, copyAll.Steps.copyAll.width⟩
/-- The instructions of our memset, at the address `pc`. -/
def memsetCode (pc : BitVec 64) : Code := ⟨pc, fillAll.Steps.fillAll.listing, fillAll.Steps.fillAll.width⟩

/-! ## From a proved function to the assumption -/
/-- The addresses of `f`'s instructions. -/
def CodeAt (f : Code) (q : BitVec 64) : Prop := ∃ i < f.text.count, q = Layout.pc f.pc f.text i

/-- A check of the listing: only ordinary instructions and `ret`, no NOP. -/
def simple (f : Code) : Bool := (List.range f.text.count).all fun i =>
  f.text.words i != Listing.Op.nop.encode && (wordContinuesOk (f.text.words i) || f.text.words i == CalleeFrame.retX30Word)

theorem simple_returns {f : Code} {next : BitVec 64} (words : simple f = true) (away : ¬ CodeAt f next) : f.returnsTo next = true := by
  unfold simple at words
  unfold Code.returnsTo
  rw [List.all_eq_true] at words ⊢
  intro i mem
  have ok := words i mem
  rw [Bool.and_eq_true, bne_iff_ne] at ok
  dsimp only
  rw [Bool.and_eq_true, bne_iff_ne, ite_eq_right (fun e => ok.1 (beq_iff_eq.mp e))]
  exact ⟨fun e => away ⟨i, List.mem_range.mp mem, e.symm⟩, ok.2⟩

/-- Two runs of the same length from one state end in one state. -/
theorem same_end {main : Nat} {k l l' : LinuxK} {s t u : State} {xs ys : List RunStep} {ks ls : List LinuxK} {os ps}
    (p : PathOf (cycleEdge main) k s xs ks os l t) (q : PathOf (cycleEdge main) k s ys ls ps l' u) (len : xs.length = ys.length) : t = u := by
  induction p generalizing ys ls ps with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ _ => simp at len
  | cons pre e _ ih =>
    cases q with
    | nil => simp at len
    | cons pre' e' tail =>
      cases step_unique e e' (pre.trans pre'.symm)
      cases e.2.2.2.2.1
      cases e'.2.2.2.2.1
      exact ih tail (by simpa using len)

/-- A function without calls of its own, proved in the view in which only its own code counts (`only`), comes back as the assumption wants it. -/
theorem comes {plan : AccessPlan} {E : Env} {f : Code} {room n : Nat} {scope : BitVec 64 → Prop} {Post : State → Prop} {v : State} (good : E.Safe)
    (det : CodeDet E.code) (loaded : Loaded plan E [f]) (words : simple f = true) (live : 0 < f.text.count) (first : Layout.pc f.pc f.text 0 = f.pc)
    (enter : Supplied E f.pc room v) (away : ¬ CodeAt f v.regs.gpr[30])
    (claim : Called f [] plan (only E [f] v.regs.gpr[30]) v (Returns plan (only E [f] v.regs.gpr[30]) v scope n Post)) :
    ∃ u, Way (Until E v) n v u ∧ At E v.regs.gpr[30] u ∧ LowFloats v u ∧ Post u := by
  obtain ⟨w, resume⟩ := enter.back
  have back : ∀ c ∈ [f], c.returnsTo v.regs.gpr[30] = true := by
    intro c mem
    obtain rfl := List.mem_singleton.mp mem
    exact simple_returns words away
  have start : At E (Layout.pc f.pc f.text 0) v := by rw [first]; exact enter.ready
  have ends := claim (only_loaded loaded) (only_safe good back) (only_det det) (only_at live start)
  have low : v.regs.gpr[30].toNat < 2^55 := by have := good.low _ _ resume; omega
  obtain ⟨u, small, log, _, _⟩ := ends low rfl
  obtain ⟨t, go, ready, post, _⟩ := comesBack good det loaded live back resume start rfl ends
  obtain ⟨zs, _, _, p, la, _⟩ := small.path 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨ws, _, _, q, lb, _⟩ := go.path 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain rfl : u = t := same_end p q (la.trans lb.symm)
  refine ⟨u, fun main k => ?_, ready, fun r _ _ => ?_, post⟩
  · obtain ⟨zs, ks, os, path, len, each⟩ := log.visits main k
    refine ⟨zs, ks, os, path, len, fun st mem => ?_⟩
    obtain ⟨inside, _, op, _, _, retired⟩ := each st mem
    rintro (d | d)
    · exact inside.1 d.1
    · exact d.2 ⟨_, retired.code.1⟩
  · have wide := congrArg (fun z : BitVec 128 => z.extractLsb' 0 64) (go.vec r)
    simpa only [BitVec.extractLsb'_extractLsb'_of_le (show 0 + 64 ≤ 128 by decide)] using wide

theorem rd (r : BitVec 5) (g : Vector (BitVec 64) 31) (h : r.toNat < 31) : IsaWitness.Release.Export.KitL1.rd64G r g = g[r.toNat] := by
  simp [IsaWitness.Release.Export.KitL1.rd64G, Nat.ne_of_lt h, h]

/-- The address of byte `m` in the round that has just counted down to it. -/
theorem place {g : Vector (BitVec 64) 31} {sp a : BitVec 64} {m : Nat} (r : BitVec 5) (hr : r.toNat < 31) (base : g[r.toNat] = a) (count : g[2] = BitVec.ofNat 64 m) :
    baseOf g sp r + IsaWitness.Release.Export.KitL1.rd64G 2 g = a + BitVec.ofNat 64 m := by
  rw [baseOf, ite_eq_right (Nat.ne_of_lt hr), rd r g hr, rd 2 g (by decide), base]
  exact congrArg (a + ·) count

theorem down {x : BitVec 64} {m : Nat} (h : x.toNat = m + 1) : x - 1#64 = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem byte_back (d : BitVec 8) (x : BitVec 64) (h : x.setWidth 8 = d) (j : Nat) (hj : j < 1) : (x.extractLsb' 0 8).extractLsb' (8 * j) 8 = d := by
  obtain rfl : j = 0 := by omega
  subst h
  apply BitVec.eq_of_toNat_eq
  simp

/-- What holds before each round, `m` rounds before the end: the last bytes are written, `xs` says what they shall be. -/
structure Left (s : State) (xs : List (BitVec 8)) (m : Nat) (t : StateSnap) : Prop where
  sp : t.sp = s.regs.SP_EL0
  count : t.g[2].toNat = m
  kept : ∀ j (hj : j < 31), j ≠ 2 → j ≠ 3 → t.g[j] = s.regs.gpr[j]
  written : ∀ i (h : i < xs.length), m ≤ i → t.V (s.regs.gpr[0] + BitVec.ofNat 64 i) = some xs[i]
  rest : ∀ q, ¬ InFootX s.regs.gpr[0] xs.length q → t.V q = memory s q

/-- One round writes byte `m`. -/
theorem Left.round {s : State} {xs : List (BitVec 8)} {m : Nat} {t t' : StateSnap} (h : Left s xs (m + 1) t) (lt : m < xs.length) (low : s.regs.gpr[0].toNat + xs.length ≤ 2^55)
    {f : Nat → BitVec 8} (sp : t'.sp = t.sp) (count : t'.g[2] = t.g[2] - 1#64) (kept : ∀ j (hj : j < 31), j ≠ 2 → j ≠ 3 → t'.g[j] = t.g[j])
    (mem : t'.V = patch t.V (s.regs.gpr[0] + BitVec.ofNat 64 m) 1 f) (value : f 0 = xs[m]) : Left s xs m t' := by
  have at_ : ∀ q, t'.V q = if (q - (s.regs.gpr[0] + BitVec.ofNat 64 m)).toNat < 1 then some (f (q - (s.regs.gpr[0] + BitVec.ofNat 64 m)).toNat) else t.V q := fun q => by rw [mem]; rfl
  refine ⟨sp.trans h.sp, ?_, fun j hj a b => (kept j hj a b).trans (h.kept j hj a b), fun i hi ge => ?_, fun q out => ?_⟩
  · rw [count, down h.count, BitVec.toNat_ofNat]
    have := t.g[2].isLt
    have := h.count
    omega
  · rw [at_]
    by_cases e : i = m
    · subst e
      simp [value]
    · rw [ite_eq_right, h.written i hi (by omega)]
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  · rw [at_, ite_eq_right, h.rest q out]
    intro c
    refine out ⟨m, lt, ?_⟩
    have z : q - (s.regs.gpr[0] + BitVec.ofNat 64 m) = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    exact (BitVec.sub_eq_iff_eq_add.mp z).trans (BitVec.zero_add _)

/-- The last instruction, `ret`, behind a run that is known. -/
theorem home {plan : AccessPlan} {E : Env} {s u : State} {pc : BitVec 64} {n : Nat} {t : StateSnap} {scope : BitVec 64 → Prop} (good : E.Safe) (det : CodeDet E.code)
    (row : Return.RetRow plan E pc) (run : Run E n s u) (log : Recorded plan E scope n s u) (cursor : At E pc u) (snap : atSnap s t u) (link : t.g[30] = s.regs.gpr[30])
    {Post : State → Prop} (post : ∀ v, atSnap s t v → Post v) : Returns plan E s scope (n + 1) Post := by
  intro low lr
  obtain ⟨_, placed⟩ := row.placed
  obtain ⟨v, last, stop, snap', log'⟩ := Recorded.stepReturn (P := scope) (v := t) good det row.code (by rwa [link, lr]) (link.trans lr) cursor snap placed
  exact ⟨v, run.append last, log.append log', stop, post v snap'⟩

/-! ## memcpy -/
section
open copyAll copyAll.Steps.copyAll
variable {plan : AccessPlan} {E : Env} {pc : BitVec 64} {s : State} {xs : List (BitVec 8)}

theorem copied (l : Loaded plan E [memcpyCode pc]) (good : E.Safe) (det : CodeDet E.code) (low : s.regs.gpr[0].toNat + xs.length ≤ 2^55)
    (source : ∀ i (h : i < xs.length), ReadOK s (memory s) (s.regs.gpr[1] + BitVec.ofNat 64 i) 1 xs[i])
    (dest : ∀ i < xs.length, WriteNormalOK E s (s.regs.gpr[0] + BitVec.ofNat 64 i) 1)
    (apart : ∀ i < xs.length, ∀ j < xs.length, s.regs.gpr[0] + BitVec.ofNat 64 i ≠ s.regs.gpr[1] + BitVec.ofNat 64 j) :
    ∀ m ≤ xs.length, ∀ u t, At E (site ⟨pc⟩ 0) u → atSnap s t u → Left s xs m t →
      ∃ v t', Run E (5 * m + 1) u v ∧ At E (site ⟨pc⟩ 5) v ∧ atSnap s t' v ∧ Left s xs 0 t' ∧ Recorded plan E (fun _ => True) (5 * m + 1) u v := by
  intro m
  induction m with
  | zero =>
    intro _ u t here snap left
    have zero : t.g[2] = 0#64 := BitVec.eq_of_toNat_eq left.count
    obtain ⟨v, run, there, snap', log⟩ := path0.body (img := ⟨pc⟩) l good det s (fun _ => True) t
      ((CompareValue.cbzX _ 2 (by decide) rfl).trans (decide_eq_true zero)) u here snap
    exact ⟨v, _, run, there, snap', ⟨left.sp, left.count, left.kept, left.written, left.rest⟩, log⟩
  | succ m ih =>
    intro le u t here snap left
    have lt : m < xs.length := le
    have more : t.g[2] ≠ 0#64 := fun z => by have := congrArg BitVec.toNat z; rw [left.count] at this; exact absurd this (Nat.succ_ne_zero m)
    have two : (path1.after1 ⟨pc⟩ t).g[2] = t.g[2] - 1#64 := (Scalar.written _ (by decide) rfl _).trans (Scalar.subX _ _ _ _ _ _ (by decide))
    have regs : ∀ j (hj : j < 31), j ≠ 2 → (path1.after1 ⟨pc⟩ t).g[j] = t.g[j] := fun j hj ne => Scalar.kept _ hj (Ne.symm ne) _
    have regs3 : ∀ j (hj : j < 31), j ≠ 3 → (path1.after2 ⟨pc⟩ t xs[m]).g[j] = (path1.after1 ⟨pc⟩ t).g[j] := fun j hj ne => Scalar.kept _ hj (Ne.symm ne) _
    have three : (path1.after2 ⟨pc⟩ t xs[m]).g[3] = xs[m].setWidth 64 := (Scalar.written _ (by decide) rfl _).trans (IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW _ (by decide))
    have from_ := place (sp := (path1.after1 ⟨pc⟩ t).sp) 1 (by decide) ((regs 1 (by decide) (by decide)).trans (left.kept 1 (by decide) (by decide) (by decide))) (two.trans (down left.count))
    have to := place (sp := (path1.after2 ⟨pc⟩ t xs[m]).sp) 0 (by decide)
      (((regs3 0 (by decide) (by decide)).trans (regs 0 (by decide) (by decide))).trans (left.kept 0 (by decide) (by decide) (by decide)))
      ((regs3 2 (by decide) (by decide)).trans (two.trans (down left.count)))
    have old := source m lt
    have read : ReadOK s t.V (s.regs.gpr[1] + BitVec.ofNat 64 m) 1 xs[m] := by
      refine ⟨fun j hj => ?_, old.normal, old.low⟩
      refine (left.rest _ ?_).trans (old.bytes j hj)
      obtain rfl : j = 0 := by omega
      rintro ⟨i, hi, e⟩
      exact apart i hi m lt (e.symm.trans (BitVec.add_zero _))
    obtain ⟨v, run, there, snap', log⟩ := path1.body (img := ⟨pc⟩) l good det s (fun _ => True) t xs[m]
      ((CompareValue.cbzX _ 2 (by decide) rfl).trans (decide_eq_false more)) (by rw [from_]; exact ⟨old.low, Nat.mod_one _, fun _ _ => trivial⟩)
      (by rw [from_]; exact read) (by rw [to]; exact ⟨(dest m lt).access.low, Nat.mod_one _, fun _ _ => trivial⟩) (by rw [to]; exact dest m lt) u here snap
    have next : Left s xs m (path1.out ⟨pc⟩ t xs[m]) := by
      refine left.round lt low rfl ((regs3 2 (by decide) (by decide)).trans two) (fun j hj a b => (regs3 j hj b).trans (regs j hj a))
        (f := fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 3 (IsaWitness.Release.Export.KitL1.onGpr (path1.after2 ⟨pc⟩ t xs[m]).g))).extractLsb' (8 * j) 8) ?_ ?_
      · rw [← to]; rfl
      · rw [data_b _ 3 (by decide) three]
        exact byte_back _ _ (by apply BitVec.eq_of_toNat_eq; simp) 0 (by decide)
    obtain ⟨w, t', run', there', snap'', left', log'⟩ := ih (Nat.le_of_lt le) v _ there snap' next
    have sum : 5 + (5 * m + 1) = 5 * (m + 1) + 1 := by omega
    exact ⟨w, t', sum ▸ run.append run', there', snap'', left', sum ▸ log.append log'⟩

theorem memcpyRight {room : Nat} (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E [memcpyCode pc]) {v : State} (enter : Supplied E pc room v)
    (away : ¬ CodeAt (memcpyCode pc) v.regs.gpr[30]) (owes : Library.memcpy.Owes room E v) : Behaves Library.memcpy E room v := by
  obtain ⟨⟨ys, area, count⟩, dest', apart'⟩ := owes
  have dest : Space room E v v.regs.gpr[0] ys.length := by rw [count]; exact dest'
  have apart : ∀ i < ys.length, ∀ j < ys.length, v.regs.gpr[0] + BitVec.ofNat 64 i ≠ v.regs.gpr[1] + BitVec.ofNat 64 j := by rw [count]; exact apart'
  have entry : Layout.pc pc listing 0 = pc := by simp [Layout.pc, listing]
  obtain ⟨u, way, ready, floats, t, snap, left⟩ := comes (scope := fun _ => True) (n := 5 * ys.length + 1 + 1) (Post := fun u => ∃ t, atSnap v t u ∧ Left v ys 0 t)
    good det loaded (by change simple (memcpyCode 0) = true; decide +kernel) (by change 0 < 6; decide) entry enter away fun l safe det' start => by
      obtain ⟨u, t, run, there, snap, left, log⟩ := copied l safe det' dest.low area.read (fun i hi => ⟨⟨(dest.write i hi).access, (dest.write i hi).inW⟩, (dest.write i hi).normal⟩) apart
        ys.length (Nat.le_refl _) v (initial v) start (startSnap v) ⟨rfl, count.symm, fun _ _ _ _ => rfl, fun i hi ge => absurd hi (Nat.not_lt.mpr ge), fun _ _ => rfl⟩
      exact home safe det' (Layout.checkedRet (t := listing) (i := 5) l (by decide +kernel)) run log there snap (left.kept 30 (by decide) (by decide) (by decide)) fun w h => ⟨t, h, left⟩
  have small : ∀ i < ys.length, Untagged (v.regs.gpr[0] + BitVec.ofNat 64 i) := fun i hi => untagged_at dest.low hi
  refine ⟨_, u, ⟨ready.1, snap.2.2.1.trans left.sp⟩, way, ⟨ready, snap.1, snap.2.2.1.trans left.sp, fun j h ge _ => ?_, floats, fun q low no _ => ?_, ?_, fun i hi => ?_⟩⟩
  · simp only [snap.2.1]
    exact left.kept j h (by omega) (by omega)
  · refine (snap.2.2.2.2 q low).trans (left.rest q ?_)
    rw [count]
    exact no
  · simp only [snap.2.1]
    exact left.kept 0 (by decide) (by decide) (by decide)
  · rw [← count] at hi
    exact (snap.2.2.2.2 _ (small i hi)).trans ((left.written i hi (Nat.zero_le _)).trans (area.byte hi).symm)

/-- THE ASSUMPTION IS TRUE for our memcpy, for every state and all BLs: `away` says that no BL stands right in front of it. -/
theorem memcpyAssumed {room : Nat} (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E [memcpyCode pc]) {sites : List (BitVec 64)}
    (away : ∀ b ∈ sites, ¬ CodeAt (memcpyCode pc) (b + 4#64)) : AssumedAt Library.memcpy E room s pc sites := by
  have entry : Layout.pc pc listing 0 = pc := by simp [Layout.pc, listing]
  refine ⟨⟨_, entry ▸ (loaded_mem _ loaded _ (List.mem_singleton_self _)).code 0 (by change 0 < 6; decide)⟩, fun b mem v enter supplied owes => ?_⟩
  obtain ⟨_, u, _, here, calls⟩ := enter
  exact memcpyRight good det loaded supplied (by rw [calls.link, here.1]; exact away b mem) owes
end

/-! ## memset -/
section
open fillAll fillAll.Steps.fillAll
variable {plan : AccessPlan} {E : Env} {pc : BitVec 64} {s : State}

theorem filled (l : Loaded plan E [memsetCode pc]) (good : E.Safe) (det : CodeDet E.code) {n : Nat} (low : s.regs.gpr[0].toNat + n ≤ 2^55)
    (dest : ∀ i < n, WriteNormalOK E s (s.regs.gpr[0] + BitVec.ofNat 64 i) 1) :
    ∀ m ≤ n, ∀ u t, At E (site ⟨pc⟩ 0) u → atSnap s t u → Left s (List.replicate n (s.regs.gpr[1].setWidth 8)) m t →
      ∃ v t', Run E (4 * m + 1) u v ∧ At E (site ⟨pc⟩ 4) v ∧ atSnap s t' v ∧ Left s (List.replicate n (s.regs.gpr[1].setWidth 8)) 0 t' ∧
        Recorded plan E (fun _ => True) (4 * m + 1) u v := by
  intro m
  induction m with
  | zero =>
    intro _ u t here snap left
    have zero : t.g[2] = 0#64 := BitVec.eq_of_toNat_eq left.count
    obtain ⟨v, run, there, snap', log⟩ := path0.body (img := ⟨pc⟩) l good det s (fun _ => True) t
      ((CompareValue.cbzX _ 2 (by decide) rfl).trans (decide_eq_true zero)) u here snap
    exact ⟨v, _, run, there, snap', ⟨left.sp, left.count, left.kept, left.written, left.rest⟩, log⟩
  | succ m ih =>
    intro lt u t here snap left
    have more : t.g[2] ≠ 0#64 := fun z => by have := congrArg BitVec.toNat z; rw [left.count] at this; exact absurd this (Nat.succ_ne_zero m)
    have two : (path1.after1 ⟨pc⟩ t).g[2] = t.g[2] - 1#64 := (Scalar.written _ (by decide) rfl _).trans (Scalar.subX _ _ _ _ _ _ (by decide))
    have regs : ∀ j (hj : j < 31), j ≠ 2 → (path1.after1 ⟨pc⟩ t).g[j] = t.g[j] := fun j hj ne => Scalar.kept _ hj (Ne.symm ne) _
    have to := place (sp := (path1.after1 ⟨pc⟩ t).sp) 0 (by decide) ((regs 0 (by decide) (by decide)).trans (left.kept 0 (by decide) (by decide) (by decide))) (two.trans (down left.count))
    obtain ⟨v, run, there, snap', log⟩ := path1.body (img := ⟨pc⟩) l good det s (fun _ => True) t
      ((CompareValue.cbzX _ 2 (by decide) rfl).trans (decide_eq_false more))
      (by rw [to]; exact ⟨(dest m lt).access.low, Nat.mod_one _, fun _ _ => trivial⟩) (by rw [to]; exact dest m lt) u here snap
    have next : Left s (List.replicate n (s.regs.gpr[1].setWidth 8)) m (path1.out ⟨pc⟩ t) := by
      refine left.round (by rw [List.length_replicate]; exact lt) (by rw [List.length_replicate]; exact low) rfl two (fun j hj a _ => regs j hj a)
        (f := fun j => (Sail.BitVec.castWidth (m := 1 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 8 1 (IsaWitness.Release.Export.KitL1.onGpr (path1.after1 ⟨pc⟩ t).g))).extractLsb' (8 * j) 8) ?_ ?_
      · rw [← to]; rfl
      · rw [data_b _ 1 (by decide) ((regs 1 (by decide) (by decide)).trans (left.kept 1 (by decide) (by decide) (by decide))), List.getElem_replicate]
        exact byte_back _ _ rfl 0 (by decide)
    obtain ⟨w, t', run', there', snap'', left', log'⟩ := ih (Nat.le_of_lt lt) v _ there snap' next
    have sum : 4 + (4 * m + 1) = 4 * (m + 1) + 1 := by omega
    exact ⟨w, t', sum ▸ run.append run', there', snap'', left', sum ▸ log.append log'⟩

theorem memsetRight {room : Nat} (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E [memsetCode pc]) {v : State} (enter : Supplied E pc room v)
    (away : ¬ CodeAt (memsetCode pc) v.regs.gpr[30]) (owes : Library.memset.Owes room E v) : Behaves Library.memset E room v := by
  have dest : Space room E v v.regs.gpr[0] v.regs.gpr[2].toNat := owes
  have entry : Layout.pc pc listing 0 = pc := by simp [Layout.pc, listing]
  have size := List.length_replicate (n := v.regs.gpr[2].toNat) (a := v.regs.gpr[1].setWidth 8)
  obtain ⟨u, way, ready, floats, t, snap, left⟩ := comes (scope := fun _ => True) (n := 4 * v.regs.gpr[2].toNat + 1 + 1)
    (Post := fun u => ∃ t, atSnap v t u ∧ Left v (List.replicate v.regs.gpr[2].toNat (v.regs.gpr[1].setWidth 8)) 0 t)
    good det loaded (by change simple (memsetCode 0) = true; decide +kernel) (by change 0 < 5; decide) entry enter away fun l safe det' start => by
      obtain ⟨u, t, run, there, snap, left, log⟩ := filled l safe det' dest.low (fun i hi => ⟨⟨(dest.write i hi).access, (dest.write i hi).inW⟩, (dest.write i hi).normal⟩)
        v.regs.gpr[2].toNat (Nat.le_refl _) v (initial v) start (startSnap v)
        ⟨rfl, rfl, fun _ _ _ _ => rfl, fun i hi ge => absurd (size ▸ hi) (Nat.not_lt.mpr ge), fun _ _ => rfl⟩
      exact home safe det' (Layout.checkedRet (t := listing) (i := 4) l (by decide +kernel)) run log there snap (left.kept 30 (by decide) (by decide) (by decide)) fun w h => ⟨t, h, left⟩
  refine ⟨_, u, ⟨ready.1, snap.2.2.1.trans left.sp⟩, way, ⟨ready, snap.1, snap.2.2.1.trans left.sp, fun j h ge _ => ?_, floats, fun q low no _ => ?_, ?_, fun i hi => ?_⟩⟩
  · simp only [snap.2.1]
    exact left.kept j h (by omega) (by omega)
  · refine (snap.2.2.2.2 q low).trans (left.rest q ?_)
    rw [size]
    exact no
  · simp only [snap.2.1]
    exact left.kept 0 (by decide) (by decide) (by decide)
  · refine (snap.2.2.2.2 _ (untagged_at dest.low hi)).trans ((left.written i (size.symm ▸ hi) (Nat.zero_le _)).trans ?_)
    rw [List.getElem_replicate]

/-- THE ASSUMPTION IS TRUE for our memset, for every state and all BLs: `away` says that no BL stands right in front of it. -/
theorem memsetAssumed {room : Nat} (good : E.Safe) (det : CodeDet E.code) (loaded : Loaded plan E [memsetCode pc]) {sites : List (BitVec 64)}
    (away : ∀ b ∈ sites, ¬ CodeAt (memsetCode pc) (b + 4#64)) : AssumedAt Library.memset E room s pc sites := by
  have entry : Layout.pc pc listing 0 = pc := by simp [Layout.pc, listing]
  refine ⟨⟨_, entry ▸ (loaded_mem _ loaded _ (List.mem_singleton_self _)).code 0 (by change 0 < 5; decide)⟩, fun b mem v enter supplied owes => ?_⟩
  obtain ⟨_, u, _, here, calls⟩ := enter
  exact memsetRight good det loaded supplied (by rw [calls.link, here.1]; exact away b mem) owes
end

end CertiFFI.Card.Entry.CallSafety.Claim.Library.Own
end
