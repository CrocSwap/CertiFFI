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
public import CertiFFI.Card.Entry.CallSafety.SavePair

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Pointed.OpenIt
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  open_itPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x494⟩

namespace Steps.open_it

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨3, 7, 1⟩
  | 1 => .ldrU ⟨1, 508, 1, 1⟩
  | 2 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 3 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 4 => .ldrU ⟨1, 0, 1, 1⟩
  | 5 => .ldrU ⟨1, 1, 1, 1⟩
  | 6 => .ldrU ⟨1, 1, 1, 1⟩
  | 7 => .blr ⟨1⟩
  | 8 => .addImm ⟨1, 0, 0, 1, 0⟩
  | 9 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 11
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xf00000e1, 0xf947f021, 0xa9bf7bfd, 0x910003fd, 0xf9400021, 0xf9400421, 0xf9400421, 0xd63f0020, 0x91000400, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 1 then 8 else if i = 2 then 16 else if i = 4 then 8 else if i = 5 then 8 else if i = 6 then 8 else if i = 9 then 8 else 1
abbrev site (img : Image) := Layout.pc img.open_itPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.open_itPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).open_itPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x494) (by decide +kernel) page low h (by decide +kernel)

end Steps.open_it

end CertiFFI.Card.Tests.Pointed.OpenIt

namespace CertiFFI.Card.Tests.Pointed.OpenIt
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

end CertiFFI.Card.Tests.Pointed.OpenIt

namespace CertiFFI.Card.Tests.Pointed.OpenIt.Steps.open_it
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 4, 5, 6, 8, 9]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

namespace path0
def after0 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (AddressRelative.Adrp.operands (⟨3, 7, 1⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨3, 7, 1⟩)) (snapRegs (site img 0) t.g t.sp 0#4)), t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  (⟨(((after0 img t)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), ((after0 img t)).sp, ((after0 img t)).fl, ((after0 img t)).V⟩ : StateSnap)

def after2 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  ByteAccess.savePair (after1 img t d1) ⟨1, 126, 30, 31, 29⟩ ((after1 img t d1).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after3 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  ⟨(after2 img t d1).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) (after2 img t d1).g (after2 img t d1).sp 0#4)).1, (after2 img t d1).sp, (after2 img t d1).fl, (after2 img t d1).V⟩

def after4 (img : Image) (t : StateSnap) (d1 : BitVec 64) (d4 : BitVec 64) : StateSnap :=
  (⟨(((after3 img t d1)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), ((after3 img t d1)).sp, ((after3 img t d1)).fl, ((after3 img t d1)).V⟩ : StateSnap)

def after5 (img : Image) (t : StateSnap) (d1 : BitVec 64) (d4 : BitVec 64) (d5 : BitVec 64) : StateSnap :=
  (⟨(((after4 img t d1 d4)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d5)))), ((after4 img t d1 d4)).sp, ((after4 img t d1 d4)).fl, ((after4 img t d1 d4)).V⟩ : StateSnap)

def after6 (img : Image) (t : StateSnap) (d1 : BitVec 64) (d4 : BitVec 64) (d5 : BitVec 64) (d6 : BitVec 64) : StateSnap :=
  (⟨(((after5 img t d1 d4 d5)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d6)))), ((after5 img t d1 d4 d5)).sp, ((after5 img t d1 d4 d5)).fl, ((after5 img t d1 d4 d5)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d1 : BitVec 64) (d4 : BitVec 64) (d5 : BitVec 64) (d6 : BitVec 64) : StateSnap := (after6 img t d1 d4 d5 d6)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d1 : BitVec 64) (d4 : BitVec 64) (d5 : BitVec 64) (d6 : BitVec 64)
    (span1 : SpanAt P ((baseOf ((after0 img t)).g ((after0 img t)).sp 1 + BitVec.ofInt 64 (4064))) 8 8)
    (perm1 : ReadOK s (after0 img t).V ((baseOf ((after0 img t)).g ((after0 img t)).sp 1 + BitVec.ofInt 64 (4064))) 8 d1)
    (span2 : SpanAt P ((after1 img t d1).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack2 : stackOK (after1 img t d1).sp 31)
    (perm2 : WriteNormalOK E s ((after1 img t d1).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16)
    (span4 : SpanAt P ((baseOf ((after3 img t d1)).g ((after3 img t d1)).sp 1 + BitVec.ofInt 64 (0))) 8 8)
    (perm4 : ReadOK s (after3 img t d1).V ((baseOf ((after3 img t d1)).g ((after3 img t d1)).sp 1 + BitVec.ofInt 64 (0))) 8 d4)
    (span5 : SpanAt P ((baseOf ((after4 img t d1 d4)).g ((after4 img t d1 d4)).sp 1 + BitVec.ofInt 64 (8))) 8 8)
    (perm5 : ReadOK s (after4 img t d1 d4).V ((baseOf ((after4 img t d1 d4)).g ((after4 img t d1 d4)).sp 1 + BitVec.ofInt 64 (8))) 8 d5)
    (span6 : SpanAt P ((baseOf ((after5 img t d1 d4 d5)).g ((after5 img t d1 d4 d5)).sp 1 + BitVec.ofInt 64 (8))) 8 8)
    (perm6 : ReadOK s (after5 img t d1 d4 d5).V ((baseOf ((after5 img t d1 d4 d5)).g ((after5 img t d1 d4 d5)).sp 1 + BitVec.ofInt 64 (8))) 8 d6) :
    RecordedContractN plan E P 7 (site img 0) (site img 7)
      (atSnap s t) (atSnap s (out img t d1 d4 d5 d6)) := by
  intro u cur snap
  have part0 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (AddressRelative.Adrp.operands (⟨3, 7, 1⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨3, 7, 1⟩)) (snapRegs (site img 0) a.g a.sp 0#4)), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step0 := stepAdrpTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨3, 7, 1⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
    have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
      (l.code 0 (by decide)) (l.planAt 0 (by decide))
      (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
    exact ⟨v0,r0,a0,(by dsimp only [atSnap]; exact s0),h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t u cur snap
  clear part0
  have part1 (a : StateSnap)
      (span1 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (4064))) 8 8)
      (perm1 : ReadOK s a.V ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (4064))) 8 d1) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem1Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (4064)))) ⟨1,508,1,1⟩ (d1)
      ((l).code 1 (by decide)) ((l).code 2 (by decide))
      (word_continues 1 (by decide)) (word_noRaise 1 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm1) (beq_iff_eq.mpr (span1).aligned)
    have mem1 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 1) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (4064)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (4064))))
      ((l).planAt 1 (by decide)) (det) ((l).code 1 (by decide))
      (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span1) ⟨rfl,(d1),(perm1)⟩ mem1Timed
    obtain ⟨v1,r1,a1,s1,h1⟩ := mem1 u cur snap
    exact ⟨v1,r1,a1,s1,h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t) span1 perm1 v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  have part2 (a : StateSnap)
      (span2 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack2 : stackOK a.sp 31)
      (perm2 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 2) (site img 3)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem2Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 2 (by decide)) (l.code 3 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack2 perm2.toWriteOK (beq_iff_eq.mpr span2.aligned)
    have mem2 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 2 (by decide)) det (l.code 2 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
      rfl stack2 (by decide) span2 perm2 mem2Timed
    obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 u cur snap
    exact ⟨v2,r2,a2,s2,h2⟩
  obtain ⟨v2,r2,a2,s2,h2⟩ := part2 (after1 img t d1) span2 stack2 perm2 v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear part2 run1 r2 log1 h2 a1 s1
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step3 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after2 img t d1) v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear part3 run2 r3 log2 h3 a2 s2
  have part4 (a : StateSnap)
      (span4 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))) 8 8)
      (perm4 : ReadOK s a.V ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))) 8 d4) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem4Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0)))) ⟨1,0,1,1⟩ (d4)
      ((l).code 4 (by decide)) ((l).code 5 (by decide))
      (word_continues 4 (by decide)) (word_noRaise 4 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm4) (beq_iff_eq.mpr (span4).aligned)
    have mem4 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d4)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 1) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))))
      ((l).planAt 4 (by decide)) (det) ((l).code 4 (by decide))
      (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span4) ⟨rfl,(d4),(perm4)⟩ mem4Timed
    obtain ⟨v4,r4,a4,s4,h4⟩ := mem4 u cur snap
    exact ⟨v4,r4,a4,s4,h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after3 img t d1) span4 perm4 v3 a3 s3
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear part4 run3 r4 log3 h4 a3 s3
  have part5 (a : StateSnap)
      (span5 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))) 8 8)
      (perm5 : ReadOK s a.V ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))) 8 d5) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d5)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem5Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8)))) ⟨1,1,1,1⟩ (d5)
      ((l).code 5 (by decide)) ((l).code 6 (by decide))
      (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm5) (beq_iff_eq.mpr (span5).aligned)
    have mem5 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d5)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 1) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))))
      ((l).planAt 5 (by decide)) (det) ((l).code 5 (by decide))
      (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span5) ⟨rfl,(d5),(perm5)⟩ mem5Timed
    obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 u cur snap
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t d1 d4) span5 perm5 v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear part5 run4 r5 log4 h5 a4 s4
  have part6 (a : StateSnap)
      (span6 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))) 8 8)
      (perm6 : ReadOK s a.V ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))) 8 d6) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d6)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem6Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8)))) ⟨1,1,1,1⟩ (d6)
      ((l).code 6 (by decide)) ((l).code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm6) (beq_iff_eq.mpr (span6).aligned)
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d6)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 1) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (8))))
      ((l).planAt 6 (by decide)) (det) ((l).code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span6) ⟨rfl,(d6),(perm6)⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t d1 d4 d5) span6 perm6 v5 a5 s5
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear part6 run5 r6 log5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path0

namespace path1
def after8 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 8) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩

def after9 (img : Image) (t : StateSnap) (lo9 : BitVec 64) (hi9 : BitVec 64) : StateSnap :=
  ⟨(((after8 img t).g.setIfInBounds 29 lo9).setIfInBounds 30 hi9), ((after8 img t).sp + BitVec.ofInt 64 (16)), (after8 img t).fl, (after8 img t).V⟩

def out (img : Image) (t : StateSnap) (lo9 : BitVec 64) (hi9 : BitVec 64) : StateSnap := (after9 img t lo9 hi9)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo9 : BitVec 64) (hi9 : BitVec 64)
    (span9 : SpanAt P (after8 img t).sp 16 8)
    (stack9 : stackOK (after8 img t).sp 31)
    (perm9 : ReadOK s (after8 img t).V (after8 img t).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo9 hi9)) :
    RecordedContractN plan E P 2 (site img 8) (site img 10)
      (atSnap s t) (atSnap s (out img t lo9 hi9)) := by
  intro u cur snap
  have part8 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 8) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step8 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 1, 0⟩) (l.code 8 (by decide)) (l.code 9 (by decide)) (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v8,_,r8,a8,s8⟩ := step8 u cur snap
    have h8 := Recorded.noData (P := P) r8 det cur (op := listing.op 8)
      (l.code 8 (by decide)) (l.planAt 8 (by decide))
      (word_continues 8 (by decide)).ne (word_noRaise 8 (by decide)) rfl
    exact ⟨v8,r8,a8,(by dsimp only [atSnap]; exact s8),h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 t u cur snap
  clear part8
  have part9 (a : StateSnap)
      (span9 : SpanAt P a.sp 16 8)
      (stack9 : stackOK a.sp 31)
      (perm9 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo9 hi9)) :
      RecordedContractN plan E P 1 (site img 9) (site img 10)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo9).setIfInBounds 30 hi9), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem9Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo9) (hi := hi9)
      ⟨1, 2, 30, 31, 29⟩ (l.code 9 (by decide)) (l.code 10 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack9 rfl) perm9
    have mem9 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo9).setIfInBounds 30 hi9), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 9 (by decide)) det (l.code 9 (by decide))
      (word_continues 9 (by decide)) (word_noRaise 9 (by decide)) rfl
      (BitVec.add_zero a.sp) stack9 (by decide) span9 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo9 hi9),perm9⟩ mem9Timed
    obtain ⟨v9,r9,a9,s9,h9⟩ := mem9 u cur snap
    exact ⟨v9,r9,a9,s9,h9⟩
  obtain ⟨v9,r9,a9,s9,h9⟩ := part9 (after8 img t) span9 stack9 perm9 v8 a8 s8
  have run9 := r8.append r9
  have log9 := h8.append h9
  clear part9 r8 r9 h8 h9 a8 s8
  exact ⟨v9,run9,a9,s9,log9⟩

end path1

end CertiFFI.Card.Tests.Pointed.OpenIt.Steps.open_it
end
