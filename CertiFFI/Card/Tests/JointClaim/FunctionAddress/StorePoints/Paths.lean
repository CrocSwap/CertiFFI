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
namespace CertiFFI.Card.Tests.FunctionAddress.StorePoints
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  storePC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x5f0⟩

namespace Steps.store

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨0, 0, 1⟩
  | 1 => .addImm ⟨1, 1, 1, 1472, 0⟩
  | 2 => .strU ⟨1, 1, 0, 1⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 4
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0x90000001, 0x91170021, 0xf9000401, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 2 then 8 else 1
abbrev site (img : Image) := Layout.pc img.storePC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.storePC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).storePC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x5f0) (by decide +kernel) page low h (by decide +kernel)

end Steps.store

end CertiFFI.Card.Tests.FunctionAddress.StorePoints

namespace CertiFFI.Card.Tests.FunctionAddress.StorePoints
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

end CertiFFI.Card.Tests.FunctionAddress.StorePoints

namespace CertiFFI.Card.Tests.FunctionAddress.StorePoints.Steps.store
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


abbrev checkedWords : List Nat := [0, 1, 2]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

namespace path0
def after0 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (AddressRelative.Adrp.operands (⟨0, 0, 1⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨0, 0, 1⟩)) (snapRegs (site img 0) t.g t.sp 0#4)), t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after0 img t).g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 1, 1, 1472, 0⟩ : AddSubImm.Fields) (snapRegs (site img 1) (after0 img t).g (after0 img t).sp 0#4)).1, (after0 img t).sp, (after0 img t).fl, (after0 img t).V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  (⟨((after1 img t)).g, ((after1 img t)).sp, ((after1 img t)).fl, patch ((after1 img t)).V (((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + BitVec.ofInt 64 (8)))) 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (IsaWitness.Release.Export.KitL1.onGpr ((after1 img t)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def out (img : Image) (t : StateSnap) : StateSnap := (after2 img t)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap)
    (span2 : SpanAt P ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + BitVec.ofInt 64 (8))) 8 8)
    (perm2 : WriteNormalOK E s ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + BitVec.ofInt 64 (8))) 8) :
    RecordedContractN plan E P 3 (site img 0) (site img 3)
      (atSnap s t) (atSnap s (out img t)) := by
  intro u cur snap
  have step0 := stepAdrpTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨0, 0, 1⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  have step1 := stepAddGprTimed good det (s₀ := s) (g := (after0 img t).g)
    (sp := (after0 img t).sp) (fl := (after0 img t).fl) (V := (after0 img t).V) (⟨1, 1, 1, 1472, 0⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 v0 a0 s0
  have h1 := Recorded.noData (P := P) r1 det a0 (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear step1 r0 r1 h0 h1 a0 s0
  have mem2Timed := stepStrUTimed (good) (det) (s₀ := s)
    (g := ((after1 img t)).g) (sp := ((after1 img t)).sp) (fl := ((after1 img t)).fl) (V := ((after1 img t)).V)
    (b := ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + BitVec.ofInt 64 (8)))) ⟨1,1,0,1⟩
    ((l).code 2 (by decide)) ((l).code 3 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm2).toWriteOK (beq_iff_eq.mpr (span2).aligned)
  have mem2 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after1 img t)) (z := (after2 img t )) (rn := 0) (ix := none) (wr := true)
    (size := 8) (off := BitVec.ofInt 64 (8)) (b := ((baseOf ((after1 img t)).g ((after1 img t)).sp 0 + BitVec.ofInt 64 (8))))
    ((l).planAt 2 (by decide)) (det) ((l).code 2 (by decide))
    (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span2) (perm2) mem2Timed
  obtain ⟨v2,r2,a2,s2,h2⟩ := mem2 v1 a1 s1
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear mem2Timed mem2 run1 r2 log1 h2 a1 s1
  exact ⟨v2,run2,a2,s2,log2⟩

end path0

end CertiFFI.Card.Tests.FunctionAddress.StorePoints.Steps.store
end
