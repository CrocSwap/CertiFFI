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
namespace CertiFFI.Card.Tests.CallVisible.TwiceStub
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  twice_stubPC : BitVec 64

def image (base : BitVec 64) : Image := ⟨base + 0x510⟩

namespace Steps.twice_stub

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨3, 7, 16⟩
  | 1 => .ldrU ⟨1, 504, 16, 17⟩
  | 2 => .addImm ⟨1, 16, 16, 4032, 0⟩
  | _ => .br ⟨17⟩

def listing : Listing.Text where
  entry := 0
  count := 4
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xf00000f0, 0xf947e211, 0x913f0210, 0xd61f0220] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 1 then 8 else 1
abbrev site (img : Image) := Layout.pc img.twice_stubPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.twice_stubPC listing width

def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (image base).twice_stubPC) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (site (image base) i) (listing.words i)) :
    Loaded (image base) (accessPlan base) E :=
  Layout.placed_moved (address := 0x510) (by decide +kernel) page low h (by decide +kernel)

end Steps.twice_stub

end CertiFFI.Card.Tests.CallVisible.TwiceStub

namespace CertiFFI.Card.Tests.CallVisible.TwiceStub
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

end CertiFFI.Card.Tests.CallVisible.TwiceStub

namespace CertiFFI.Card.Tests.CallVisible.TwiceStub.Steps.twice_stub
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
  ⟨t.g.setIfInBounds (AddressRelative.Adrp.operands (⟨3, 7, 16⟩)).Rd.toNat (IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands (⟨3, 7, 16⟩)) (snapRegs (site img 0) t.g t.sp 0#4)), t.sp, t.fl, t.V⟩

def after1 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  (⟨(((after0 img t)).g.setIfInBounds 17 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (d1)))), ((after0 img t)).sp, ((after0 img t)).fl, ((after0 img t)).V⟩ : StateSnap)

def after2 (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap :=
  ⟨(after1 img t d1).g.setIfInBounds 16 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 16, 16, 4032, 0⟩ : AddSubImm.Fields) (snapRegs (site img 2) (after1 img t d1).g (after1 img t d1).sp 0#4)).1, (after1 img t d1).sp, (after1 img t d1).fl, (after1 img t d1).V⟩

def out (img : Image) (t : StateSnap) (d1 : BitVec 64) : StateSnap := (after2 img t d1)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d1 : BitVec 64)
    (span1 : SpanAt P ((baseOf ((after0 img t)).g ((after0 img t)).sp 16 + BitVec.ofInt 64 (4032))) 8 8)
    (perm1 : ReadOK s (after0 img t).V ((baseOf ((after0 img t)).g ((after0 img t)).sp 16 + BitVec.ofInt 64 (4032))) 8 d1) :
    RecordedContractN plan E P 3 (site img 0) (site img 3)
      (atSnap s t) (atSnap s (out img t d1)) := by
  intro u cur snap
  have step0 := stepAdrpTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨3, 7, 16⟩) (l.code 0 (by decide)) (l.code 1 (by decide)) (word_continues 0 (by decide)) (word_noRaise 0 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (l.code 0 (by decide)) (l.planAt 0 (by decide))
    (word_continues 0 (by decide)).ne (word_noRaise 0 (by decide)) rfl
  clear step0
  have mem1Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after0 img t)).g) (sp := ((after0 img t)).sp) (fl := ((after0 img t)).fl) (V := ((after0 img t)).V)
    (b := ((baseOf ((after0 img t)).g ((after0 img t)).sp 16 + BitVec.ofInt 64 (4032)))) ⟨1,504,16,17⟩ (d1)
    ((l).code 1 (by decide)) ((l).code 2 (by decide))
    (word_continues 1 (by decide)) (word_noRaise 1 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (perm1) (beq_iff_eq.mpr (span1).aligned)
  have mem1 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after0 img t)) (z := (after1 img t d1)) (rn := 16) (ix := none) (wr := false)
    (size := 8) (off := BitVec.ofInt 64 (4032)) (b := ((baseOf ((after0 img t)).g ((after0 img t)).sp 16 + BitVec.ofInt 64 (4032))))
    ((l).planAt 1 (by decide)) (det) ((l).code 1 (by decide))
    (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span1) ⟨rfl,(d1),(perm1)⟩ mem1Timed
  obtain ⟨v1,r1,a1,s1,h1⟩ := mem1 v0 a0 s0
  have run1 := r0.append r1
  have log1 := h0.append h1
  clear mem1Timed mem1 r0 r1 h0 h1 a0 s0
  have step2 := stepAddGprTimed good det (s₀ := s) (g := (after1 img t d1).g)
    (sp := (after1 img t d1).sp) (fl := (after1 img t d1).fl) (V := (after1 img t d1).V) (⟨1, 16, 16, 4032, 0⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := run1.append r2
  have log2 := log1.append h2
  clear step2 run1 r2 log1 h2 a1 s1
  exact ⟨v2,run2,a2,s2,log2⟩

end path0

end CertiFFI.Card.Tests.CallVisible.TwiceStub.Steps.twice_stub
end
