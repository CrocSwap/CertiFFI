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
namespace CertiFFI.Card.Tests.Drop
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  dropPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x560⟩

namespace Steps.drop

def ops : Nat → Listing.Op
  | 0 => .ldrU ⟨1, 1, 0, 0⟩
  | 1 => .orr ⟨1, 0, 1, 0, 31, 16⟩
  | _ => .br ⟨16⟩

def listing : Listing.Text where
  entry := 0
  count := 3
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xf9400400, 0xaa0103f0, 0xd61f0200] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 0 then 8 else 1
abbrev site (img : Image) := Layout.pc img.dropPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.dropPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).dropPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x560) (by decide +kernel) page low h (by decide +kernel)

end Steps.drop

end CertiFFI.Card.Tests.Drop

namespace CertiFFI.Card.Tests.Drop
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

end CertiFFI.Card.Tests.Drop

namespace CertiFFI.Card.Tests.Drop.Steps.drop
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


abbrev checkedWords : List Nat := [0, 1]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

namespace path0
def after0 (_img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap :=
  (⟨((t).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d0)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def after1 (img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap :=
  ⟨(after0 img t d0).g.setIfInBounds (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 16⟩)).Rd.toNat (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands (⟨1, 0, 1, 0, 31, 16⟩)) (IsaWitness.Release.Export.KitL1.onGpr (after0 img t d0).g)).1, (after0 img t d0).sp, (after0 img t d0).fl, (after0 img t d0).V⟩

def out (img : Image) (t : StateSnap) (d0 : BitVec 64) : StateSnap := (after1 img t d0)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d0 : BitVec 64)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))) 8 8)
    (perm0 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))) 8 d0) :
    RecordedContractN plan E P 2 (site img 0) (site img 2)
      (atSnap s t) (atSnap s (out img t d0)) := by
  intro u cur snap
  have mem0Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8)))) ⟨1,1,0,0⟩ (d0)
    ((l).code 0 (by decide)) ((l).code 1 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm0) (beq_iff_eq.mpr (span0).aligned)
  have mem0 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after0 img t d0)) (rn := 0) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (8))))
    ((l).planAt 0 (by decide)) (det) ((l).code 0 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span0) ⟨rfl,(d0),(perm0)⟩ mem0Timed
  obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
  clear mem0Timed mem0
  have step1 := stepOrrTimed good det (s₀ := s) (g := (after0 img t d0).g)
    (sp := (after0 img t d0).sp) (fl := (after0 img t d0).fl) (V := (after0 img t d0).V) (⟨1, 0, 1, 0, 31, 16⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear step1 r0 r1 h0 h1 a0 s0
  exact ⟨v1,run1,a1,s1,log1⟩

end path0

end CertiFFI.Card.Tests.Drop.Steps.drop
end
