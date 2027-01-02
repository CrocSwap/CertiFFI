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
namespace CertiFFI.Card.Tests.Pointed.ByTable
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  by_tablePC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x430⟩

namespace Steps.by_table

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨3, 7, 1⟩
  | 1 => .ldrU ⟨1, 509, 1, 1⟩
  | 2 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 3 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 4 => .blr ⟨1⟩
  | 5 => .addImm ⟨1, 0, 0, 1, 0⟩
  | 6 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 8
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xf00000e1, 0xf947f421, 0xa9bf7bfd, 0x910003fd, 0xd63f0020, 0x91000400, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 1 then 8 else if i = 2 then 16 else if i = 6 then 8 else 1
abbrev site (img : Image) := Layout.pc img.by_tablePC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.by_tablePC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).by_tablePC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x430) (by decide +kernel) page low h (by decide +kernel)

end Steps.by_table

end CertiFFI.Card.Tests.Pointed.ByTable

namespace CertiFFI.Card.Tests.Pointed.ByTable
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

end CertiFFI.Card.Tests.Pointed.ByTable

namespace CertiFFI.Card.Tests.Pointed.ByTable.Steps.by_table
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
def after0 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (AddressRelative.Adrp.operands (⟨3, 7, 1⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨3, 7, 1⟩)) (snapRegs (site img 0) t.g t.sp 0#4)), t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  (⟨(((after0 img t)).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), ((after0 img t)).sp, ((after0 img t)).fl, ((after0 img t)).V⟩ : StateSnap)

def after2 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  ByteAccess.savePair (after1 img t d1) ⟨1, 126, 30, 31, 29⟩ ((after1 img t d1).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after3 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  ⟨(after2 img t d1).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) (after2 img t d1).g (after2 img t d1).sp 0#4)).1, (after2 img t d1).sp, (after2 img t d1).fl, (after2 img t d1).V⟩

def out (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap := (after3 img t d1)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d1 : BitVec 64)
    (span1 : SpanAt P ((baseOf ((after0 img t)).g ((after0 img t)).sp 1 + BitVec.ofInt 64 (4072))) 8 8)
    (perm1 : ReadOK s (after0 img t).V ((baseOf ((after0 img t)).g ((after0 img t)).sp 1 + BitVec.ofInt 64 (4072))) 8 d1)
    (span2 : SpanAt P ((after1 img t d1).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack2 : stackOK (after1 img t d1).sp 31)
    (perm2 : WriteNormalOK E s ((after1 img t d1).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
    RecordedContractN plan E P 4 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t d1)) := by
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
      (span1 : SpanAt P ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (4072))) 8 8)
      (perm1 : ReadOK s a.V ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (4072))) 8 d1) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem1Timed := stepLdrUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (4072)))) ⟨1,509,1,1⟩ (d1)
      ((l).code 1 (by decide)) ((l).code 2 (by decide))
      (word_continues 1 (by decide)) (word_noRaise 1 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm1) (beq_iff_eq.mpr (span1).aligned)
    have mem1 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 1) (ix := none) (wr := false)
      (size := 8) (off := BitVec.ofInt 64 (4072)) (b := ((baseOf (a).g (a).sp 1 + BitVec.ofInt 64 (4072))))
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
  exact ⟨v3,run3,a3,s3,log3⟩

end path0

namespace path1
def after5 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩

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
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 5) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step5 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 1, 0⟩) (l.code 5 (by decide)) (l.code 6 (by decide)) (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

end CertiFFI.Card.Tests.Pointed.ByTable.Steps.by_table
end
