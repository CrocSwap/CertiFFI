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
namespace CertiFFI.Card.Tests.Hook
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  runPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x220⟩

namespace Steps.run

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .adrp ⟨0, 8, 1⟩
  | 2 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 3 => .ldrU ⟨1, 0, 1, 1⟩
  | 4 => .blr ⟨1⟩
  | 5 => .addImm ⟨0, 0, 0, 1, 0⟩
  | 6 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 8
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x90000101, 0x910003fd, 0xf9400021, 0xd63f0020, 0x11000400, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 3 then 8 else if i = 6 then 8 else 1
abbrev site (img : Image) := Layout.pc img.runPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.runPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).runPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x220) (by decide +kernel) page low h (by decide +kernel)

end Steps.run

end CertiFFI.Card.Tests.Hook

namespace CertiFFI.Card.Tests.Hook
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

end CertiFFI.Card.Tests.Hook

namespace CertiFFI.Card.Tests.Hook.Steps.run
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

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 126, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds (AddressRelative.Adrp.operands (⟨0, 8, 1⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨0, 8, 1⟩)) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 2) (after1 img t).g (after1 img t).sp 0#4)).1, (after1 img t).sp, (after1 img t).fl, (after1 img t).V⟩

def after3 (img : Image) (t : StateSnap) (d3 : BitVec 64) : StateSnap :=
  (⟨(((after2 img t)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d3)))), ((after2 img t)).sp, ((after2 img t)).fl, ((after2 img t)).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d3 : BitVec 64) : StateSnap := (after3 img t d3)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d3 : BitVec 64)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16)
    (span3 : SpanAt P ((baseOf ((after2 img t)).g ((after2 img t)).sp 1 + BitVec.ofInt 64 (0))) 8 8)
    (perm3 : ReadOK s (after2 img t).V ((baseOf ((after2 img t)).g ((after2 img t)).sp 1 + BitVec.ofInt 64 (0))) 8 d3) :
    RecordedContractN plan E P 4 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t d3)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (span0 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack0 : stackOK a.sp 31)
      (perm0 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem0Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 0 (by decide)) (l.code 1 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack0 perm0.toWriteOK (beq_iff_eq.mpr span0.aligned)
    have mem0 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 0 (by decide)) det (l.code 0 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
      rfl stack0 (by decide) span0 perm0 mem0Timed
    obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t span0 stack0 perm0 u cur snap
  clear part0
  have part1 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (AddressRelative.Adrp.operands (⟨0, 8, 1⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨0, 8, 1⟩)) (snapRegs (site img 1) a.g a.sp 0#4)), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step1 := stepAdrpTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 8, 1⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v1,_,r1,a1,s1⟩ := step1 u cur snap
    have h1 := Recorded.noData (P := P) r1 det cur (op := listing.op 1)
      (l.code 1 (by decide)) (l.planAt 1 (by decide))
      (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
    exact ⟨v1,r1,a1,(by dsimp only [atSnap]; exact s1),h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t) v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  have part2 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 2) (site img 3)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 2) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step2 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v2,_,r2,a2,s2⟩ := step2 u cur snap
    have h2 := Recorded.noData (P := P) r2 det cur (op := listing.op 2)
      (l.code 2 (by decide)) (l.planAt 2 (by decide))
      (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
    exact ⟨v2,r2,a2,(by dsimp only [atSnap]; exact s2),h2⟩
  obtain ⟨v2,r2,a2,s2,h2⟩ := part2 (after1 img t) v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear part2 run1 r2 log1 h2 a1 s1
  have part3 (a : StateSnap)
      (span3 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))) 8 8)
      (perm3 : ReadOK s a.V ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))) 8 d3) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d3)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem3Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0)))) ⟨1,0,1,1⟩ (d3)
      ((l).code 3 (by decide)) ((l).code 4 (by decide))
      (word_continues 3 (by decide)) (word_noRaise 3 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm3) (beq_iff_eq.mpr (span3).aligned)
    have mem3 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d3)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 1) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (0))))
      ((l).planAt 3 (by decide)) (det) ((l).code 3 (by decide))
      (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span3) ⟨rfl,(d3),(perm3)⟩ mem3Timed
    obtain ⟨v3,r3,a3,s3,h3⟩ := mem3 u cur snap
    exact ⟨v3,r3,a3,s3,h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after2 img t) span3 perm3 v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear part3 run2 r3 log2 h3 a2 s2
  exact ⟨v3,run3,a3,s3,log3⟩

end path0

namespace path1
def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨0, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩

def after6 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(((after5 img t).g.setIfInBounds 29 lo6).setIfInBounds 30 hi6), ((after5 img t).sp + BitVec.ofInt 64 (16)), (after5 img t).fl, (after5 img t).V⟩

def out (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap := (after6 img t lo6 hi6)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64)
    (span6 : SpanAt P (after5 img t).sp 16 8)
    (stack6 : stackOK (after5 img t).sp 31)
    (perm6 : ReadOK s (after5 img t).V (after5 img t).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6)) :
    RecordedContractN plan E P 2 (site img 5) (site img 7)
      (atSnap s t) (atSnap s (out img t lo6 hi6)) := by
  intro u cur snap
  have part5 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨0, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 0, 1, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v5,_,r5,a5,s5⟩ := step5 u cur snap
    have h5 := Recorded.noData (P := P) r5 det cur (op := listing.op 5)
      (l.code 5 (by decide)) (l.planAt 5 (by decide))
      (word_continues 5 (by decide)).ne (word_noRaise 5 (by decide)) rfl
    exact ⟨v5,r5,a5,(by dsimp only [atSnap]; exact s5),h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t u cur snap
  clear part5
  have part6 (a : StateSnap)
      (span6 : SpanAt P a.sp 16 8)
      (stack6 : stackOK a.sp 31)
      (perm6 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6)) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo6).setIfInBounds 30 hi6), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem6Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo6) (hi := hi6)
      ⟨1, 2, 30, 31, 29⟩ (l.code 6 (by decide)) (l.code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack6 rfl) perm6
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo6).setIfInBounds 30 hi6), (a.sp + BitVec.ofInt 64 (16)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 6 (by decide)) det (l.code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      (BitVec.add_zero a.sp) stack6 (by decide) span6 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6),perm6⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) span6 stack6 perm6 v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path1

end CertiFFI.Card.Tests.Hook.Steps.run
end
