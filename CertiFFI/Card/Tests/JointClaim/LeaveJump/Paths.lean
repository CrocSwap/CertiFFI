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
namespace CertiFFI.Card.Tests.LeaveJump
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  nextPC : BitVec 64

def image : Image := ⟨0x100000e0⟩

namespace Steps.next

def ops : Nat → Listing.Op
  | 0 => .subsImm ⟨1, 31, 0, 9, 0⟩
  | 1 => .condBranch ⟨3, 8⟩
  | 2 => .addImm ⟨1, 0, 0, 1, 0⟩
  | 3 => .ret ⟨30⟩
  | _ => .jump 67108849

def listing : Listing.Text where
  entry := 0
  count := 5
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xf100241f, 0x54000068, 0x91000400, 0xd65f03c0, 0x17fffff1] := by
  decide +kernel

def width (_ : Nat) : Nat := 1
abbrev site (img : Image) := Layout.pc img.nextPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.nextPC listing width

def accessPlan := Layout.plan (fun _ => image.nextPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.nextPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.next

end CertiFFI.Card.Tests.LeaveJump

namespace CertiFFI.Card.Tests.LeaveJump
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

end CertiFFI.Card.Tests.LeaveJump

namespace CertiFFI.Card.Tests.LeaveJump.Steps.next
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


abbrev checkedWords : List Nat := [0, 2]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

theorem edges_ok : [(1, 4, 3#19)].all (fun (e : Nat × Nat × BitVec 19) => Loop.edgeOK listing e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem edge1 : Loop.edgeOK listing 1 4 3#19 = true :=
  List.all_eq_true.mp edges_ok (1, 4, 3#19) (by decide)

namespace path0
def after0 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 9, 0⟩ : AddSubImm.Fields) (snapRegs (site img 0) t.g t.sp 0#4)).1, t.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 9, 0⟩ : AddSubImm.Fields) (snapRegs (site img 0) t.g t.sp 0#4)).2), t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  (after0 img t)

def out (img : Image) (t : StateSnap) : StateSnap := (after1 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard1 : ∃ fl, (after0 img t).fl = some fl ∧ condHolds 8 fl = true) :
    RecordedContractN plan E P 2 (site img 0) (site img 4)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepSubsImmTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 31, 0, 9, 0⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  obtain ⟨v1,r1,a1,s1,h1⟩ := Loop.latch (P := P) (s := s) (t := (after0 img t))
    l good det 1 4 ⟨3, 8⟩ true rfl edge1 a0 s0 guard1.choose_spec.1 guard1.choose_spec.2
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear r0 r1 h0 h1 a0 s0
  exact ⟨v1,run1,a1,s1,log1⟩

end path0

namespace path1
def after0 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 31 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 9, 0⟩ : AddSubImm.Fields) (snapRegs (site img 0) t.g t.sp 0#4)).1, t.sp, some ((IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 0, 9, 0⟩ : AddSubImm.Fields) (snapRegs (site img 0) t.g t.sp 0#4)).2), t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  (after0 img t)

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 2) (after1 img t).g (after1 img t).sp 0#4)).1, (after1 img t).sp, (after1 img t).fl, (after1 img t).V⟩

def out (img : Image) (t : StateSnap) : StateSnap := (after2 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (guard1 : ∃ fl, (after0 img t).fl = some fl ∧ condHolds 8 fl = false) :
    RecordedContractN plan E P 3 (site img 0) (site img 3)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepSubsImmTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 31, 0, 9, 0⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  obtain ⟨v1,r1,a1,s1,h1⟩ := Loop.latch (P := P) (s := s) (t := (after0 img t))
    l good det 1 4 ⟨3, 8⟩ false rfl edge1 a0 s0 guard1.choose_spec.1 guard1.choose_spec.2
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear r0 r1 h0 h1 a0 s0
  have step2 := stepAddGprTimed good det (s₀ := s) (g := (after1 img t).g)
    (sp := (after1 img t).sp) (fl := (after1 img t).fl) (V := (after1 img t).V) (⟨1, 0, 0, 1, 0⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear step2 run1 r2 log1 h2 a1 s1
  exact ⟨v2,run2,a2,s2,log2⟩

end path1

end CertiFFI.Card.Tests.LeaveJump.Steps.next
end
