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
public import CertiFFI.Card.Entry.CallSafety.SavePair

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.JumpSize
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  jump_sizePC : BitVec 64

def image : Image := ⟨0x100007f0⟩

namespace Steps.jump_size

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨1, 3, 0⟩
  | 1 => .adr ⟨0, 4, 16⟩
  | 2 => .br ⟨16⟩
  | 3 => .movz ⟨1, 0, 0, 0⟩
  | 4 => .ret ⟨30⟩
  | 5 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 6 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 7 => .bl 17
  | 8 => .addImm ⟨1, 0, 0, 1, 0⟩
  | 9 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 11
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xb4000060, 0x10000090, 0xd61f0200, 0xd2800000, 0xd65f03c0, 0xa9bf7bfd, 0x910003fd, 0x94000011, 0x91000400, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 5 then 16 else if i = 9 then 8 else 1
abbrev site (img : Image) := Layout.pc img.jump_sizePC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.jump_sizePC listing width

def accessPlan := Layout.plan (fun _ => image.jump_sizePC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.jump_sizePC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.jump_size

end CertiFFI.Card.Tests.JumpSize

namespace CertiFFI.Card.Tests.JumpSize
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

end CertiFFI.Card.Tests.JumpSize

namespace CertiFFI.Card.Tests.JumpSize.Steps.jump_size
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


abbrev checkedWords : List Nat := [1, 3, 5, 6, 8, 9]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(0, 3, 3#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge0 : Loop.edgeOK listing 0 3 3#19 = true :=
  List.all_eq_true.mp edges_ok (0, 3, 3#19) (by decide)

namespace path0
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after3 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (after0 img t).g), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after3 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : cbzIsZero 1 0 t.g = true) :
    RecordedContractN plan E P 2 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (guard0 : cbzIsZero 1 0 a.g = true) :
      RecordedContractN plan E P 1 (site img 0) (site img 3)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 0 3 ⟨1, 3, 0⟩ true rfl edge0 cur snap guard0
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t guard0 u cur snap
  clear part0
  have part3 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 3) (site img 4)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) a.g), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step3 := stepMovzTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 0, 0, 0⟩) (l.code 3 (by decide)) (l.code 4 (by decide)) (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v3,_,r3,a3,s3⟩ := step3 u cur snap
    have h3 := Recorded.noData (P := P) r3 det cur (op := listing.op 3)
      (l.code 3 (by decide)) (l.planAt 3 (by decide))
      (word_continues 3 (by decide)).ne (word_noRaise 3 (by decide)) rfl
    exact ⟨v3,r3,a3,(by dsimp only [atSnap]; exact s3),h3⟩
  obtain ⟨v3,r3,a3,s3,h3⟩ := part3 (after0 img t) v0 a0 s0
  have run3 := r0.append r3
  have log3 := h0.append h3
  clear part3 r0 r3 h0 h3 a0 s0
  exact ⟨v3,run3,a3,s3,log3⟩

end path0

namespace path1
def after0 (_img : Image) (t : StateSnap) : StateSnap :=
  { t with fl := none }

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds (AddressRelative.Adr.operands (⟨0, 4, 16⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU false (AddressRelative.Adr.operands (⟨0, 4, 16⟩)) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)), (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after1 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard0 : cbzIsZero 1 0 t.g = false) :
    RecordedContractN plan E P 2 (site img 0) (site img 2)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part0 (a : StateSnap)
      (guard0 : cbzIsZero 1 0 a.g = false) :
      RecordedContractN plan E P 1 (site img 0) (site img 1)
        (atSnap s a) (atSnap s ({ a with fl := none })) := by
    intro u cur snap
    obtain ⟨v0,r0,a0,s0,h0⟩ := Loop.guardStep (P := P) (s := s) (t := a)
      l good det 0 3 ⟨1, 3, 0⟩ false rfl edge0 cur snap guard0
    exact ⟨v0,r0,a0,s0,h0⟩
  obtain ⟨v0,r0,a0,s0,h0⟩ := part0 t guard0 u cur snap
  clear part0
  have part1 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 1) (site img 2)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds (AddressRelative.Adr.operands (⟨0, 4, 16⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU false (AddressRelative.Adr.operands (⟨0, 4, 16⟩)) (snapRegs (site img 1) a.g a.sp 0#4)), a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step1 := stepAdrTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨0, 4, 16⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
    obtain ⟨v1,_,r1,a1,s1⟩ := step1 u cur snap
    have h1 := Recorded.noData (P := P) r1 det cur (op := listing.op 1)
      (l.code 1 (by decide)) (l.planAt 1 (by decide))
      (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
    exact ⟨v1,r1,a1,(by dsimp only [atSnap]; exact s1),h1⟩
  obtain ⟨v1,r1,a1,s1,h1⟩ := part1 (after0 img t) v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear part1 r0 r1 h0 h1 a0 s0
  exact ⟨v1,run1,a1,s1,log1⟩

end path1

/- path2, the `br` at instruction 2, is no step proof of the tool: rule `Rest.landBr`. The tool wrote this file for the same program with `b` in place of `br`; instruction 2 and its word are put in by hand. -/

namespace path3
def after5 (_img : Image) (t : StateSnap) : StateSnap :=
  ByteAccess.savePair t ⟨1, 126, 30, 31, 29⟩ (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩)

def after6 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after5 img t).g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 6) (after5 img t).g (after5 img t).sp 0#4)).1, (after5 img t).sp, (after5 img t).fl, (after5 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after6 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (span5 : SpanAt P (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
    (stack5 : stackOK t.sp 31)
    (perm5 : WriteNormalOK E s (t.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
    RecordedContractN plan E P 2 (site img 5) (site img 7)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have part5 (a : StateSnap)
      (span5 : SpanAt P (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 16)
      (stack5 : stackOK a.sp 31)
      (perm5 : WriteNormalOK E s (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16) :
      RecordedContractN plan E P 1 (site img 5) (site img 6)
        (atSnap s a) (atSnap s (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) := by
    intro u cur snap
    have mem5Timed := ByteAccess.savePairTimed good det (s := s) (a := a) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      ⟨1, 126, 30, 31, 29⟩ (l.code 5 (by decide)) (l.code 6 (by decide))
      (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
      (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl rfl (by decide) rfl rfl stack5 perm5.toWriteOK (beq_iff_eq.mpr span5.aligned)
    have mem5 := ByteAccess.recordAt (scope := P) (s := s)
      (a := a) (z := (ByteAccess.savePair a ⟨1, 126, 30, 31, 29⟩ (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))) (rn := 31) (ix := none) (wr := true)
      (size := 16) (off := LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (b := (a.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩))
      (l.planAt 5 (by decide)) det (l.code 5 (by decide))
      (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
      rfl stack5 (by decide) span5 perm5 mem5Timed
    obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 u cur snap
    exact ⟨v5,r5,a5,s5,h5⟩
  obtain ⟨v5,r5,a5,s5,h5⟩ := part5 t span5 stack5 perm5 u cur snap
  clear part5
  have part6 (a : StateSnap) :
      RecordedContractN plan E P 1 (site img 6) (site img 7)
        (atSnap s a) (atSnap s (⟨a.g.setIfInBounds 29 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 29, 31, 0, 0⟩ : AddSubImm.Fields) (snapRegs (site img 6) a.g a.sp 0#4)).1, a.sp, a.fl, a.V⟩)) := by
    intro u cur snap
    have step6 := stepAddGprTimed good det (s₀ := s) (g := a.g)
      (sp := a.sp) (fl := a.fl) (V := a.V) (⟨1, 29, 31, 0, 0⟩) (l.code 6 (by decide)) (l.code 7 (by decide)) (word_continues 6 (by decide)) (word_noRaise 6 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v6,_,r6,a6,s6⟩ := step6 u cur snap
    have h6 := Recorded.noData (P := P) r6 det cur (op := listing.op 6)
      (l.code 6 (by decide)) (l.planAt 6 (by decide))
      (word_continues 6 (by decide)).ne (word_noRaise 6 (by decide)) rfl
    exact ⟨v6,r6,a6,(by dsimp only [atSnap]; exact s6),h6⟩
  obtain ⟨v6,r6,a6,s6,h6⟩ := part6 (after5 img t) v5 a5 s5
  have run6 := r5.append r6
  have log6 := h5.append h6
  clear part6 r5 r6 h5 h6 a5 s5
  exact ⟨v6,run6,a6,s6,log6⟩

end path3

namespace path4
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

end path4

end CertiFFI.Card.Tests.JumpSize.Steps.jump_size
end
