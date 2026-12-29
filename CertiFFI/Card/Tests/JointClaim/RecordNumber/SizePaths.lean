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
public import CertiFFI.Card.Walk.OpStepSigned

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.RecordNumber.Size
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  record_sizePC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x7a0⟩

namespace Steps.record_size

def ops : Nat → Listing.Op
  | 0 => .ldrhU ⟨0, 0, 0⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 2
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0x79400000, 0xd65f03c0] := by
  decide +kernel

def width (_ : Nat) : Nat := 1
abbrev site (img : Image) := Layout.pc img.record_sizePC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.record_sizePC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).record_sizePC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x7a0) (by decide +kernel) page low h (by decide +kernel)

end Steps.record_size

end CertiFFI.Card.Tests.RecordNumber.Size

namespace CertiFFI.Card.Tests.RecordNumber.Size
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

end CertiFFI.Card.Tests.RecordNumber.Size

namespace CertiFFI.Card.Tests.RecordNumber.Size.Steps.record_size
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


abbrev checkedWords : List Nat := [0]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

namespace path0
def after0 (_img : Image) (t : StateSnap) (d0 : BitVec 16) : StateSnap :=
  (⟨((t).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 16 32 false (Sail.BitVec.castWidth (d0)))), (t).sp, (t).fl, (t).V⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d0 : BitVec 16) : StateSnap := (after0 img t d0)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d0 : BitVec 16)
    (span0 : SpanAt P ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 2 1)
    (perm0 : ReadOK s t.V ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))) 2 d0) :
    RecordedContractN plan E P 1 (site img 0) (site img 1)
      (atSnap s t) (atSnap s (out img t d0)) := by
  intro u cur snap
  have mem0Timed := stepLdrhUNormalTimed (good) (det) (s₀ := s)
    (g := (t).g) (sp := (t).sp) (fl := (t).fl) (V := (t).V)
    (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0)))) ⟨0,0,0⟩ (d0)
    ((l).code 0 (by decide)) ((l).code 1 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inl rfl)) (perm0)
  have mem0 := ByteAccess.recordAt (scope := P) (s := s)
    (a := t) (z := (after0 img t d0)) (rn := 0) (ix := none) (wr := false)
    (size := 2) (off := BitVec.ofInt 64 (0)) (b := ((baseOf (t).g (t).sp 0 + BitVec.ofInt 64 (0))))
    ((l).planAt 0 (by decide)) (det) ((l).code 0 (by decide))
    (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span0) ⟨rfl,(d0),(perm0)⟩ mem0Timed
  obtain ⟨v0,r0,a0,s0,h0⟩ := mem0 u cur snap
  clear mem0Timed mem0
  exact ⟨v0,r0,a0,s0,h0⟩

end path0

end CertiFFI.Card.Tests.RecordNumber.Size.Steps.record_size
end
