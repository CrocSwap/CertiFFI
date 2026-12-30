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
namespace CertiFFI.Card.Tests.Ends
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  endsPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x590⟩

namespace Steps.ends

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 116, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .subImm ⟨1, 19, 0, 1, 0⟩
  | 4 => .subsImm ⟨1, 31, 19, 63, 0⟩
  | 5 => .condBranch ⟨5, 9⟩
  | 6 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 7 => .movz ⟨1, 0, 0, 0⟩
  | 8 => .ldpPost ⟨1, 12, 30, 31, 29⟩
  | 9 => .ret ⟨30⟩
  | 10 => .addImm ⟨1, 20, 31, 32, 0⟩
  | 11 => .orr ⟨0, 0, 1, 0, 31, 2⟩
  | 12 => .orr ⟨1, 0, 0, 0, 31, 1⟩
  | 13 => .orr ⟨1, 0, 20, 0, 31, 0⟩
  | 14 => .bl 67108838
  | 15 => .ldrbReg ⟨19, 3, 0, 20, 1⟩
  | 16 => .ldrbU ⟨32, 31, 0⟩
  | 17 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 18 => .addShift ⟨1, 0, 1, 0, 0, 0⟩
  | 19 => .ldpPost ⟨1, 12, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 21
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xd1000413, 0xf100fe7f, 0x540000a9, 0xa94153f3, 0xd2800000, 0xa8c67bfd, 0xd65f03c0, 0x910083f4, 0x2a0103e2, 0xaa0003e1, 0xaa1403e0, 0x97ffffe6, 0x38736a81, 0x394083e0, 0xa94153f3, 0x8b010000, 0xa8c67bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 6 then 8 else if i = 8 then 8 else if i = 17 then 8 else if i = 19 then 8 else 1
abbrev site (img : Image) := Layout.pc img.endsPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.endsPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).endsPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x590) (by decide +kernel) page low h (by decide +kernel)

end Steps.ends

end CertiFFI.Card.Tests.Ends

namespace CertiFFI.Card.Tests.Ends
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

end CertiFFI.Card.Tests.Ends

namespace CertiFFI.Card.Tests.Ends.Steps.ends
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


abbrev checkedWords : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19]

abbrev words_ok.words : List (BitVec 32) := [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xd1000413, 0xf100fe7f, 0xa94153f3, 0xd2800000, 0xa8c67bfd, 0x910083f4, 0x2a0103e2, 0xaa0003e1, 0xaa1403e0, 0x38736a81, 0x394083e0, 0xa94153f3, 0x8b010000, 0xa8c67bfd]

theorem words_ok.all : (words_ok.words.all (fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i) = true) ∧
    ([(5, 10, 5#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true) := by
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

theorem edges_ok : [(5, 10, 5#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true :=
  words_ok.all.2

theorem edge5 : Loop.edgeOK listing 5 10 5#19 = true :=
  List.all_eq_true.mp edges_ok (5, 10, 5#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 116, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g, (after1 img t).sp, (after1 img t).fl, patch (after1 img t).V ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g))).extractLsb' (8 * j) 8)⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after2 img t).g.setIfInBounds 19 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 19, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) (after2 img t).g (after2 img t).sp 0#4)).1, (after2 img t).sp, (after2 img t).fl, (after2 img t).V⟩

def after4 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after3 img t).g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 19, 63, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) (after3 img t).g (after3 img t).sp 0#4)).1, (after3 img t).sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 19, 63, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) (after3 img t).g (after3 img t).sp 0#4)).2), (after3 img t).V⟩

def after5 (img : Image) (t : StateSnap) : StateSnap :=
  (after4 img t)

def after10 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after5 img t).g.setIfInBounds 20 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 20, 31, 32, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) (after5 img t).g (after5 img t).sp 0#4)).1, (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after11 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after10 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨0, 0, 1, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨0, 0, 1, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after10 img t).g)).1, (after10 img t).sp, (after10 img t).fl, (after10 img t).V⟩

def after12 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after11 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after11 img t).g)).1, (after11 img t).sp, (after11 img t).fl, (after11 img t).V⟩

def after13 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after12 img t).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after12 img t).g)).1, (after12 img t).sp, (after12 img t).fl, (after12 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after13 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) 16)
    (span2 : SpanAt P ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack2 : stackOK (after1 img t).sp 31)
    (perm2 : WriteNormalOK E s ((after1 img t).sp + BitVec.ofInt 64 (16)) 16)
    (guard5 : ∃ fl, (after4 img t).fl = some fl ∧ condHolds 9 fl = true) :
    RecordedContractN plan E P 10 (site img 0) (site img 14)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (span0 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) 16 16)
      (stack0 : stackOK a.sp 31)
      (perm0 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 116, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem0Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩))
      ⟨1, 116, 30, 31, 29⟩ (l.code 0 (by decide)) (l.code 1 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack0 perm0.toWriteOK (beq_iff_eq.mpr span0.aligned)
    have mem0 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 116, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩))
      (l.planAt 0 (by decide)) det (l.code 0 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
      rfl stack0 (by decide) span0 perm0 mem0Timed
    obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t span0 stack0 perm0 u cur snap
  clear part0
  have part1 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step1 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v1,_,r1,a1,s1⟩ := step1 u cur snap
    have h1 := Recorded.noData (P := P) r1 det cur (op := listing.op 1)
      (l.code 1 (by decide)) (l.planAt 1 (by decide))
      (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
    exact ⟨v1,r1,a1,(by dsimp only [atSnap]; exact s1),h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t) v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  have part2 (a : StateSnap)
      (span2 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack2 : stackOK a.sp 31)
      (perm2 : WriteNormalOK E s (a.sp + BitVec.ofInt 64 (16)) 16) :
      RecordedContractN plan E P 1 (site img 2) (site img 3)
        (atSnap s a) (atSnap s (⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) := by
    intro u cur snap
    have mem2Timed := stepStpXHalfTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16)))
      ⟨1, 2, 20, 31, 19⟩ (l.code 2 (by decide)) (l.code 3 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl stack2 perm2 (beq_iff_eq.mpr span2.aligned)
    have mem2 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 2 (by decide)) det (l.code 2 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
      rfl stack2 (by decide) span2 perm2 mem2Timed
    obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 u cur snap
    exact ⟨v2,r2,a2,s2,h2⟩
  obtain ⟨v2,r2,a2,s2,h2⟩ := part2 (after1 img t) span2 stack2 perm2 v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear part2 run1 r2 log1 h2 a1 s1
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 19 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 19, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step3 := stepSubGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 19, 0, 1, 0⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after2 img t) v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear part3 run2 r3 log2 h3 a2 s2
  have part4 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 19, 63, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).1, a.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 19, 63, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).2), a.V⟩)) := by
    intro u cur snap
    have step4 := stepSubsImmTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 31, 19, 63, 0⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v4,_,r4,a4,s4⟩ := step4 u cur snap
    have h4 := Recorded.noData (P := P) r4 det cur (op := listing.op 4)
      (l.code 4 (by decide)) (l.planAt 4 (by decide))
      (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
    exact ⟨v4,r4,a4,(by dsimp only [atSnap]; exact s4),h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after3 img t) v3 a3 s3
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear part4 run3 r4 log3 h4 a3 s3
  have part5 (a : StateSnap)
      (guard5 : ∃ fl, a.fl = some fl ∧ condHolds 9 fl = true) :
      RecordedContractN plan E P 1 (site img 5) (site img 10)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v5,r5,a5,s5,h5⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 5 10 ⟨5, 9⟩ true rfl edge5 cur snap guard5.choose_spec.1 guard5.choose_spec.2
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t) guard5 v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear part5 run4 r5 log4 h5 a4 s4
  have part10 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 10) (site img 11)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 20 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 20, 31, 32, 0⟩ : AddSubImm.Fields) (snapRegs (site img 10) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step10 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 20, 31, 32, 0⟩) (l.code 10 (by decide)) (l.code 11 (by decide)) (word_continues 10 (by decide)) (word_noRaise 10 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v10,_,r10,a10,s10⟩ := step10 u cur snap
    have h10 := Recorded.noData (P := P) r10 det cur (op := listing.op 10)
      (l.code 10 (by decide)) (l.planAt 10 (by decide))
      (word_continues 10 (by decide)).ne (word_noRaise 10 (by decide)) rfl
    exact ⟨v10,r10,a10,(by dsimp only [atSnap]; exact s10),h10⟩
  obtain ⟨v10,r10,a10,s10,h10⟩ := part10 (after5 img t) v5 a5 s5
  have run10 := run5.append r10
  have log10 := log5.append h10
  clear part10 run5 r10 log5 h10 a5 s5
  have part11 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 11) (site img 12)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨0, 0, 1, 0, 31, 2⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨0, 0, 1, 0, 31, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step11 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 0, 1, 0, 31, 2⟩) (l.code 11 (by decide)) (l.code 12 (by decide)) (word_continues 11 (by decide)) (word_noRaise 11 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v11,_,r11,a11,s11⟩ := step11 u cur snap
    have h11 := Recorded.noData (P := P) r11 det cur (op := listing.op 11)
      (l.code 11 (by decide)) (l.planAt 11 (by decide))
      (word_continues 11 (by decide)).ne (word_noRaise 11 (by decide)) rfl
    exact ⟨v11,r11,a11,(by dsimp only [atSnap]; exact s11),h11⟩
  obtain ⟨v11,r11,a11,s11,h11⟩ := part11 (after10 img t) v10 a10 s10
  have run11 := run10.append r11
  have log11 := log10.append h11
  clear part11 run10 r11 log10 h11 a10 s10
  have part12 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 12) (site img 13)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 0, 0, 31, 1⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step12 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0, 31, 1⟩) (l.code 12 (by decide)) (l.code 13 (by decide)) (word_continues 12 (by decide)) (word_noRaise 12 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v12,_,r12,a12,s12⟩ := step12 u cur snap
    have h12 := Recorded.noData (P := P) r12 det cur (op := listing.op 12)
      (l.code 12 (by decide)) (l.planAt 12 (by decide))
      (word_continues 12 (by decide)).ne (word_noRaise 12 (by decide)) rfl
    exact ⟨v12,r12,a12,(by dsimp only [atSnap]; exact s12),h12⟩
  obtain ⟨v12,r12,a12,s12,h12⟩ := part12 (after11 img t) v11 a11 s11
  have run12 := run11.append r12
  have log12 := log11.append h12
  clear part12 run11 r12 log11 h12 a11 s11
  have part13 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 13) (site img 14)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 20, 0, 31, 0⟩)) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step13 := stepOrrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 20, 0, 31, 0⟩) (l.code 13 (by decide)) (l.code 14 (by decide)) (word_continues 13 (by decide)) (word_noRaise 13 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v13,_,r13,a13,s13⟩ := step13 u cur snap
    have h13 := Recorded.noData (P := P) r13 det cur (op := listing.op 13)
      (l.code 13 (by decide)) (l.planAt 13 (by decide))
      (word_continues 13 (by decide)).ne (word_noRaise 13 (by decide)) rfl
    exact ⟨v13,r13,a13,(by dsimp only [atSnap]; exact s13),h13⟩
  obtain ⟨v13,r13,a13,s13,h13⟩ := part13 (after12 img t) v12 a12 s12
  have run13 := run12.append r13
  have log13 := log12.append h13
  clear part13 run12 r13 log12 h13 a12 s12
  exact ⟨v13,run13,a13,s13,log13⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 116, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩)

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g, (after1 img t).sp, (after1 img t).fl, patch (after1 img t).V ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr (after1 img t).g))).extractLsb' (8 * j) 8)⟩

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after2 img t).g.setIfInBounds 19 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 19, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) (after2 img t).g (after2 img t).sp 0#4)).1, (after2 img t).sp, (after2 img t).fl, (after2 img t).V⟩

def after4 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after3 img t).g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 19, 63, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) (after3 img t).g (after3 img t).sp 0#4)).1, (after3 img t).sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 19, 63, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) (after3 img t).g (after3 img t).sp 0#4)).2), (after3 img t).V⟩

def after5 (img : Image) (t : StateSnap) : StateSnap :=
  (after4 img t)

def after6 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(((after5 img t).g.setIfInBounds 19 lo6).setIfInBounds 20 hi6), (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def after7 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) : StateSnap :=
  ⟨(after6 img t lo6 hi6).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after6 img t lo6 hi6).g), (after6 img t lo6 hi6).sp, (after6 img t lo6 hi6).fl, (after6 img t lo6 hi6).V⟩

def after8 (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (lo8 : BitVec 64) (hi8 : BitVec 64) : StateSnap :=
  ⟨(((after7 img t lo6 hi6).g.setIfInBounds 29 lo8).setIfInBounds 30 hi8), ((after7 img t lo6 hi6).sp + BitVec.ofInt 64 (96)), (after7 img t lo6 hi6).fl, (after7 img t lo6 hi6).V⟩

def out (img : Image) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (lo8 : BitVec 64) (hi8 : BitVec 64) : StateSnap := (after8 img t lo6 hi6 lo8 hi8)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo6 : BitVec 64) (hi6 : BitVec 64) (lo8 : BitVec 64) (hi8 : BitVec 64)
    (span0 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) 16 16)
    (stack0 : stackOK t.sp 31)
    (perm0 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) 16)
    (span2 : SpanAt P ((after1 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack2 : stackOK (after1 img t).sp 31)
    (perm2 : WriteNormalOK E s ((after1 img t).sp + BitVec.ofInt 64 (16)) 16)
    (guard5 : ∃ fl, (after4 img t).fl = some fl ∧ condHolds 9 fl = false)
    (span6 : SpanAt P ((after5 img t).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack6 : stackOK (after5 img t).sp 31)
    (perm6 : ReadOK s (after5 img t).V ((after5 img t).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6))
    (span8 : SpanAt P (after7 img t lo6 hi6).sp 16 8)
    (stack8 : stackOK (after7 img t lo6 hi6).sp 31)
    (perm8 : ReadOK s (after7 img t lo6 hi6).V (after7 img t lo6 hi6).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo8 hi8)) :
    RecordedContractN plan E P 9 (site img 0) (site img 9)
      (atSnap s t) (atSnap s (out img t lo6 hi6 lo8 hi8)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (span0 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) 16 16)
      (stack0 : stackOK a.sp 31)
      (perm0 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 116, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem0Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩))
      ⟨1, 116, 30, 31, 29⟩ (l.code 0 (by decide)) (l.code 1 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack0 perm0.toWriteOK (beq_iff_eq.mpr span0.aligned)
    have mem0 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 116, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 116, 30, 31, 29⟩))
      (l.planAt 0 (by decide)) det (l.code 0 (by decide))
      (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
      rfl stack0 (by decide) span0 perm0 mem0Timed
    obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t span0 stack0 perm0 u cur snap
  clear part0
  have part1 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step1 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v1,_,r1,a1,s1⟩ := step1 u cur snap
    have h1 := Recorded.noData (P := P) r1 det cur (op := listing.op 1)
      (l.code 1 (by decide)) (l.planAt 1 (by decide))
      (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
    exact ⟨v1,r1,a1,(by dsimp only [atSnap]; exact s1),h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t) v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  have part2 (a : StateSnap)
      (span2 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack2 : stackOK a.sp 31)
      (perm2 : WriteNormalOK E s (a.sp + BitVec.ofInt 64 (16)) 16) :
      RecordedContractN plan E P 1 (site img 2) (site img 3)
        (atSnap s a) (atSnap s (⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) := by
    intro u cur snap
    have mem2Timed := stepStpXHalfTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16)))
      ⟨1, 2, 20, 31, 19⟩ (l.code 2 (by decide)) (l.code 3 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl stack2 perm2 (beq_iff_eq.mpr span2.aligned)
    have mem2 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨a.g, a.sp, a.fl, patch a.V (a.sp + BitVec.ofInt 64 (16)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr a.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8)⟩)) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 2 (by decide)) det (l.code 2 (by decide))
      (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
      rfl stack2 (by decide) span2 perm2 mem2Timed
    obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 u cur snap
    exact ⟨v2,r2,a2,s2,h2⟩
  obtain ⟨v2,r2,a2,s2,h2⟩ := part2 (after1 img t) span2 stack2 perm2 v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear part2 run1 r2 log1 h2 a1 s1
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 19 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 19, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 3) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step3 := stepSubGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 19, 0, 1, 0⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after2 img t) v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear part3 run2 r3 log2 h3 a2 s2
  have part4 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 4) (site img 5)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 19, 63, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).1, a.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 19, 63, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) a.g a.sp 0#4)).2), a.V⟩)) := by
    intro u cur snap
    have step4 := stepSubsImmTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 31, 19, 63, 0⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v4,_,r4,a4,s4⟩ := step4 u cur snap
    have h4 := Recorded.noData (P := P) r4 det cur (op := listing.op 4)
      (l.code 4 (by decide)) (l.planAt 4 (by decide))
      (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
    exact ⟨v4,r4,a4,(by dsimp only [atSnap]; exact s4),h4⟩
  obtain ⟨v4,r4,a4,s4,h4⟩ := part4 (after3 img t) v3 a3 s3
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear part4 run3 r4 log3 h4 a3 s3
  have part5 (a : StateSnap)
      (guard5 : ∃ fl, a.fl = some fl ∧ condHolds 9 fl = false) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (a)) := by
    intro u cur snap
    obtain ⟨v5,r5,a5,s5,h5⟩ := Loop.latch (P := P) (s := s) (t := a)
      l good det 5 10 ⟨5, 9⟩ false rfl edge5 cur snap guard5.choose_spec.1 guard5.choose_spec.2
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 (after4 img t) guard5 v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear part5 run4 r5 log4 h5 a4 s4
  have part6 (a : StateSnap)
      (span6 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack6 : stackOK a.sp 31)
      (perm6 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6)) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo6).setIfInBounds 20 hi6), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem6Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo6) (hi := hi6)
      ⟨1, 2, 20, 31, 19⟩ (l.code 6 (by decide)) (l.code 7 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack6 perm6
    have mem6 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo6).setIfInBounds 20 hi6), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 6 (by decide)) det (l.code 6 (by decide))
      (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) rfl
      rfl stack6 (by decide) span6 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo6 hi6),perm6⟩ mem6Timed
    obtain ⟨v6,r6,a6,s6,h6⟩ := mem6 u cur snap
    exact ⟨v6,r6,a6,s6,h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) span6 stack6 perm6 v5 a5 s5
  have run6 := run5.append r6
  have log6 := log5.append h6
  clear part6 run5 r6 log5 h6 a5 s5
  have part7 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 7) (site img 8)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step7 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0⟩) (l.code 7 (by decide)) (l.code 8 (by decide)) (word_continues 7 (by decide)) (word_noRaise 7 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
      (span8 : SpanAt P a.sp 16 8)
      (stack8 : stackOK a.sp 31)
      (perm8 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo8 hi8)) :
      RecordedContractN plan E P 1 (site img 8) (site img 9)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo8).setIfInBounds 30 hi8), (a.sp + BitVec.ofInt 64 (96)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem8Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo8) (hi := hi8)
      ⟨1, 12, 30, 31, 29⟩ (l.code 8 (by decide)) (l.code 9 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack8 rfl) perm8
    have mem8 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo8).setIfInBounds 30 hi8), (a.sp + BitVec.ofInt 64 (96)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 8 (by decide)) det (l.code 8 (by decide))
      (word_continues 8 (by decide)) (word_noRaise 8 (by decide)) rfl
      (BitVec.add_zero a.sp) stack8 (by decide) span8 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo8 hi8),perm8⟩ mem8Timed
    obtain ⟨v8,r8,a8,s8,h8⟩ := mem8 u cur snap
    exact ⟨v8,r8,a8,s8,h8⟩
  obtain ⟨v8,r8,a8,s8,h8⟩ := part8 (after7 img t lo6 hi6) span8 stack8 perm8 v7 a7 s7
  have run8 := run7.append r8
  have log8 := log7.append h8
  clear part8 run7 r8 log7 h8 a7 s7
  exact ⟨v8,run8,a8,s8,log8⟩

end path1

namespace path2
def after15 (_img : Image) (t : StateSnap) (d15 : BitVec 8) : StateSnap :=
  (⟨((t).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d15)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after16 (img : Image) (t : StateSnap) (d15 : BitVec 8) (d16 : BitVec 8) : StateSnap :=
  (⟨(((after15 img t d15)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d16)))), ((after15 img t d15)).sp, ((after15 img t d15)).fl, ((after15 img t d15)).V⟩ : StateSnap)

def after17 (img : Image) (t : StateSnap) (d15 : BitVec 8) (d16 : BitVec 8) (lo17 : BitVec 64) (hi17 : BitVec 64) : StateSnap :=
  ⟨(((after16 img t d15 d16).g.setIfInBounds 19 lo17).setIfInBounds 20 hi17), (after16 img t d15 d16).sp, (after16 img t d15 d16).fl, (after16 img t d15 d16).V⟩

def after18 (img : Image) (t : StateSnap) (d15 : BitVec 8) (d16 : BitVec 8) (lo17 : BitVec 64) (hi17 : BitVec 64) : StateSnap :=
  ⟨(after17 img t d15 d16 lo17 hi17).g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 1, 0, 0, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr (after17 img t d15 d16 lo17 hi17).g)).1, (after17 img t d15 d16 lo17 hi17).sp, (after17 img t d15 d16 lo17 hi17).fl, (after17 img t d15 d16 lo17 hi17).V⟩

def after19 (img : Image) (t : StateSnap) (d15 : BitVec 8) (d16 : BitVec 8) (lo17 : BitVec 64) (hi17 : BitVec 64) (lo19 : BitVec 64) (hi19 : BitVec 64) : StateSnap :=
  ⟨(((after18 img t d15 d16 lo17 hi17).g.setIfInBounds 29 lo19).setIfInBounds 30 hi19), ((after18 img t d15 d16 lo17 hi17).sp + BitVec.ofInt 64 (96)), (after18 img t d15 d16 lo17 hi17).fl, (after18 img t d15 d16 lo17 hi17).V⟩

def out (img : Image) (t : StateSnap) (d15 : BitVec 8) (d16 : BitVec 8) (lo17 : BitVec 64) (hi17 : BitVec 64) (lo19 : BitVec 64) (hi19 : BitVec 64) : StateSnap := (after19 img t d15 d16 lo17 hi17 lo19 hi19)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d15 : BitVec 8) (d16 : BitVec 8) (lo17 : BitVec 64) (hi17 : BitVec 64) (lo19 : BitVec 64) (hi19 : BitVec 64)
    (span15 : SpanAt P ((baseOf (t).g (t).sp 20 + IsaWitness.Release.Export.KitL1.rd64G 19 (t).g)) 1 1)
    (perm15 : ReadOK s t.V ((baseOf (t).g (t).sp 20 + IsaWitness.Release.Export.KitL1.rd64G 19 (t).g)) 1 d15)
    (span16 : SpanAt P ((baseOf ((after15 img t d15)).g ((after15 img t d15)).sp 31 + BitVec.ofInt 64 (32))) 1 1)
    (perm16 : ReadOK s (after15 img t d15).V ((baseOf ((after15 img t d15)).g ((after15 img t d15)).sp 31 + BitVec.ofInt 64 (32))) 1 d16)
    (stack16 : stackOK (after15 img t d15).sp 31)
    (span17 : SpanAt P ((after16 img t d15 d16).sp + BitVec.ofInt 64 (16)) 16 8)
    (stack17 : stackOK (after16 img t d15 d16).sp 31)
    (perm17 : ReadOK s (after16 img t d15 d16).V ((after16 img t d15 d16).sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo17 hi17))
    (span19 : SpanAt P (after18 img t d15 d16 lo17 hi17).sp 16 8)
    (stack19 : stackOK (after18 img t d15 d16 lo17 hi17).sp 31)
    (perm19 : ReadOK s (after18 img t d15 d16 lo17 hi17).V (after18 img t d15 d16 lo17 hi17).sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo19 hi19)) :
    RecordedContractN plan E P 5 (site img 15) (site img 20)
      (atSnap s t) (atSnap s (out img t d15 d16 lo17 hi17 lo19 hi19)) := by
  intro u cur snap
  have part15 (a : StateSnap)
      (span15 : SpanAt P ((baseOf (a).g (a).sp 20 + IsaWitness.Release.Export.KitL1.rd64G 19 (a).g)) 1 1)
      (perm15 : ReadOK s a.V ((baseOf (a).g (a).sp 20 + IsaWitness.Release.Export.KitL1.rd64G 19 (a).g)) 1 d15) :
      RecordedContractN plan E P 1 (site img 15) (site img 16)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d15)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem15Timed := stepLdrbRegTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 20 + IsaWitness.Release.Export.KitL1.rd64G 19 (a).g))) ⟨19,3,0,20,1⟩ (d15)
      ((l).code 15 (by decide)) ((l).code 16 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) rfl rfl (by decide) (by decide) (rfl) (perm15)
    have mem15 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 1 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d15)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 20) (ix := some 19) (wr := false)
      (size := 1) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (a).g (a).sp 20 + IsaWitness.Release.Export.KitL1.rd64G 19 (a).g)))
      ((l).planAt 15 (by decide)) (det) ((l).code 15 (by decide))
      (word_continues 15 (by decide)) (word_noRaise 15 (by decide)) rfl
      (rfl) (fun h => absurd h (by decide)) (by decide) (span15) ⟨rfl,(d15),(perm15)⟩ mem15Timed
    obtain ⟨v15,r15,a15,s15,h15⟩ := mem15 u cur snap
    exact ⟨v15,r15,a15,s15,h15⟩
  obtain ⟨v15,r15,a15,s15,h15⟩ := part15 t span15 perm15 u cur snap
  clear part15
  have part16 (a : StateSnap)
      (span16 : SpanAt P ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32))) 1 1)
      (perm16 : ReadOK s a.V ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32))) 1 d16)
      (stack16 : stackOK a.sp 31) :
      RecordedContractN plan E P 1 (site img 16) (site img 17)
        (atSnap s a) (atSnap s ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d16)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) := by
    intro u cur snap
    have mem16Timed := stepLdrbUTimed (good) (det) (s₀ := s)
      (g := (a).g) (sp := (a).sp) (fl := (a).fl) (V := (a).V)
      (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32)))) ⟨32,31,0⟩ (d16)
      ((l).code 16 (by decide)) ((l).code 17 (by decide))
      (word_continues 16 (by decide)) (word_noRaise 16 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
      (by decide) (rfl) (stack16) (perm16)
    have mem16 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := ((⟨((a).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth (d16)))), (a).sp, (a).fl, (a).V⟩ : StateSnap))) (rn := 31) (ix := none) (wr := false)
      (size := 1) (off := BitVec.ofInt 64 (32)) (b := ((baseOf (a).g (a).sp 31 + BitVec.ofInt 64 (32))))
      ((l).planAt 16 (by decide)) (det) ((l).code 16 (by decide))
      (word_continues 16 (by decide)) (word_noRaise 16 (by decide)) rfl
      (rfl) (stack16) (by decide) (span16) ⟨rfl,(d16),(perm16)⟩ mem16Timed
    obtain ⟨v16,r16,a16,s16,h16⟩ := mem16 u cur snap
    exact ⟨v16,r16,a16,s16,h16⟩
  obtain ⟨v16,r16,a16,s16,h16⟩ := part16 (after15 img t d15) span16 perm16 stack16 v15 a15 s15
  have run16 := r15.append r16
  have log16 := h15.append h16
  clear part16 r15 r16 h15 h16 a15 s15
  have part17 (a : StateSnap)
      (span17 : SpanAt P (a.sp + BitVec.ofInt 64 (16)) 16 8)
      (stack17 : stackOK a.sp 31)
      (perm17 : ReadOK s a.V (a.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo17 hi17)) :
      RecordedContractN plan E P 1 (site img 17) (site img 18)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 19 lo17).setIfInBounds 20 hi17), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have mem17Timed := stepLdpXTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (b := (a.sp + BitVec.ofInt 64 (16))) (lo := lo17) (hi := hi17)
      ⟨1, 2, 20, 31, 19⟩ (l.code 17 (by decide)) (l.code 18 (by decide))
      (word_continues 17 (by decide)) (word_noRaise 17 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) (by decide) rfl stack17 perm17
    have mem17 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 19 lo17).setIfInBounds 20 hi17), a.sp, a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (16)) (b := (a.sp + BitVec.ofInt 64 (16)))
      (l.planAt 17 (by decide)) det (l.code 17 (by decide))
      (word_continues 17 (by decide)) (word_noRaise 17 (by decide)) rfl
      rfl stack17 (by decide) span17 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo17 hi17),perm17⟩ mem17Timed
    obtain ⟨v17,r17,a17,s17,h17⟩ := mem17 u cur snap
    exact ⟨v17,r17,a17,s17,h17⟩
  obtain ⟨v17,r17,a17,s17,h17⟩ := part17 (after16 img t d15 d16) span17 stack17 perm17 v16 a16 s16
  have run17 := run16.append r17
  have log17 := log16.append h17
  clear part17 run16 r17 log16 h17 a16 s16
  have part18 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 18) (site img 19)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (AddSubShift.result false false (⟨1, 0, 1, 0, 0, 0⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr a.g)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step18 := stepAddShiftTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 1, 0, 0, 0⟩) (l.code 18 (by decide)) (l.code 19 (by decide)) (word_continues 18 (by decide)) (word_noRaise 18 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v18,_,r18,a18,s18⟩ := step18 u cur snap
    have h18 := Recorded.noData (P := P) r18 det cur (op := listing.op 18)
      (l.code 18 (by decide)) (l.planAt 18 (by decide))
      (word_continues 18 (by decide)).ne (word_noRaise 18 (by decide)) rfl
    exact ⟨v18,r18,a18,(by dsimp only [atSnap]; exact s18),h18⟩
  obtain ⟨v18,r18,a18,s18,h18⟩ := part18 (after17 img t d15 d16 lo17 hi17) v17 a17 s17
  have run18 := run17.append r18
  have log18 := log17.append h18
  clear part18 run17 r18 log17 h18 a17 s17
  have part19 (a : StateSnap)
      (span19 : SpanAt P a.sp 16 8)
      (stack19 : stackOK a.sp 31)
      (perm19 : ReadOK s a.V a.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo19 hi19)) :
      RecordedContractN plan E P 1 (site img 19) (site img 20)
        (atSnap s a) (atSnap s (⟨((a.g.setIfInBounds 29 lo19).setIfInBounds 30 hi19), (a.sp + BitVec.ofInt 64 (96)), a.fl, a.V⟩)) := by
    intro u cur snap
    have mem19Timed := stepLdpPostFlagsTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) (lo := lo19) (hi := hi19)
      ⟨1, 12, 30, 31, 29⟩ (l.code 19 (by decide)) (l.code 20 (by decide))
      (word_continues 19 (by decide)) (word_noRaise 19 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (stack19 rfl) perm19
    have mem19 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (⟨((a.g.setIfInBounds 29 lo19).setIfInBounds 30 hi19), (a.sp + BitVec.ofInt 64 (96)), a.fl, a.V⟩)) (rn := 31) (ix := none) (wr := false)
      (size := 16) (off := BitVec.ofInt 64 (0)) (b := a.sp)
      (l.planAt 19 (by decide)) det (l.code 19 (by decide))
      (word_continues 19 (by decide)) (word_noRaise 19 (by decide)) rfl
      (BitVec.add_zero a.sp) stack19 (by decide) span19 ⟨rfl,(IsaWitness.Release.Export.SvebM1b.pair16 lo19 hi19),perm19⟩ mem19Timed
    obtain ⟨v19,r19,a19,s19,h19⟩ := mem19 u cur snap
    exact ⟨v19,r19,a19,s19,h19⟩
  obtain ⟨v19,r19,a19,s19,h19⟩ := part19 (after18 img t d15 d16 lo17 hi17) span19 stack19 perm19 v18 a18 s18
  have run19 := run18.append r19
  have log19 := log18.append h19
  clear part19 run18 r19 log18 h19 a18 s18
  exact ⟨v19,run19,a19,s19,log19⟩

end path2

end CertiFFI.Card.Tests.Ends.Steps.ends
end
