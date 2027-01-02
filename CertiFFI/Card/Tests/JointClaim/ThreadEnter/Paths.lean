/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ThreadSteps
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
namespace CertiFFI.Card.Tests.ThreadEnter
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Image where
  enterPC : BitVec 64

def image : Image := ⟨0x4000f0⟩

namespace Steps.enter

def ops : Nat → Listing.Op
  | 0 => .mrs ⟨1, 3, 13, 0, 2, 1⟩
  | 1 => .addImm ⟨1, 1, 1, 0, 1⟩
  | 2 => .addImm ⟨1, 1, 1, 16, 0⟩
  | 3 => .ldrU ⟨0, 0, 1, 0⟩
  | 4 => .addImm ⟨0, 0, 0, 1, 0⟩
  | 5 => .strU ⟨0, 0, 1, 0⟩
  | _ => .ret ⟨30⟩

def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [0xd53bd041, 0x91400021, 0x91004021, 0xb9400020, 0x11000400, 0xb9000020, 0xd65f03c0] := by
  decide +kernel

def width (i : Nat) : Nat := if i = 3 then 4 else if i = 5 then 4 else 1
abbrev site (img : Image) := Layout.pc img.enterPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.enterPC listing width

def accessPlan := Layout.plan (fun _ => image.enterPC) (fun _ => width) [listing]

theorem loaded {E : Env}
    (h : ∀ i < listing.count, E.code (site image i) (listing.words i)) :
    Loaded image accessPlan E :=
  Layout.placed (base := fun _ => image.enterPC) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end Steps.enter

end CertiFFI.Card.Tests.ThreadEnter

namespace CertiFFI.Card.Tests.ThreadEnter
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

end CertiFFI.Card.Tests.ThreadEnter

namespace CertiFFI.Card.Tests.ThreadEnter.Steps.enter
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


abbrev checkedWords : List Nat := [1, 2, 3, 4, 5]

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem

namespace path0
def after1 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 1, 1, 0, 1⟩ : AddSubImm.Fields) (snapRegs (site img 1) t.g t.sp 0#4)).1, t.sp, t.fl, t.V⟩

def after2 (img : Image) (t : StateSnap) : StateSnap :=
  ⟨(after1 img t).g.setIfInBounds 1 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 1, 1, 16, 0⟩ : AddSubImm.Fields) (snapRegs (site img 2) (after1 img t).g (after1 img t).sp 0#4)).1, (after1 img t).sp, (after1 img t).fl, (after1 img t).V⟩

def after3 (img : Image) (t : StateSnap) (d3 : BitVec 32) : StateSnap :=
  (⟨(((after2 img t)).g.setIfInBounds 0 (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth (d3)))), ((after2 img t)).sp, ((after2 img t)).fl, ((after2 img t)).V⟩ : StateSnap)

def after4 (img : Image) (t : StateSnap) (d3 : BitVec 32) : StateSnap :=
  ⟨(after3 img t d3).g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨0, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (site img 4) (after3 img t d3).g (after3 img t d3).sp 0#4)).1, (after3 img t d3).sp, (after3 img t d3).fl, (after3 img t d3).V⟩

def after5 (img : Image) (t : StateSnap) (d3 : BitVec 32) : StateSnap :=
  (⟨((after4 img t d3)).g, ((after4 img t d3)).sp, ((after4 img t d3)).fl, patch ((after4 img t d3)).V (((baseOf ((after4 img t d3)).g ((after4 img t d3)).sp 1 + BitVec.ofInt 64 (0)))) 4 (fun j => (Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 0 (IsaWitness.Release.Export.KitL1.onGpr ((after4 img t d3)).g))).extractLsb' (8 * j) 8)⟩ : StateSnap)

def out (img : Image) (t : StateSnap) (d3 : BitVec 32) : StateSnap := (after5 img t d3)

theorem body {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (d3 : BitVec 32)
    (span3 : SpanAt P ((baseOf ((after2 img t)).g ((after2 img t)).sp 1 + BitVec.ofInt 64 (0))) 4 4)
    (perm3 : ReadOK s (after2 img t).V ((baseOf ((after2 img t)).g ((after2 img t)).sp 1 + BitVec.ofInt 64 (0))) 4 d3)
    (span5 : SpanAt P ((baseOf ((after4 img t d3)).g ((after4 img t d3)).sp 1 + BitVec.ofInt 64 (0))) 4 4)
    (perm5 : WriteNormalOK E s ((baseOf ((after4 img t d3)).g ((after4 img t d3)).sp 1 + BitVec.ofInt 64 (0))) 4) :
    RecordedContractN plan E P 5 (site img 1) (site img 6)
      (atSnap s t) (atSnap s (out img t d3)) := by
  intro u cur snap
  have step1 := stepAddGprTimed good det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V := t.V) (⟨1, 1, 1, 0, 1⟩) (l.code 1 (by decide)) (l.code 2 (by decide)) (word_continues 1 (by decide)) (word_noRaise 1 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v1,_,r1,a1,s1⟩ := step1 u cur snap
  have h1 := Recorded.noData (P := P) r1 det cur (op := listing.op 1)
    (l.code 1 (by decide)) (l.planAt 1 (by decide))
    (word_continues 1 (by decide)).ne (word_noRaise 1 (by decide)) rfl
  clear step1
  have step2 := stepAddGprTimed good det (s₀ := s) (g := (after1 img t).g)
    (sp := (after1 img t).sp) (fl := (after1 img t).fl) (V := (after1 img t).V) (⟨1, 1, 1, 16, 0⟩) (l.code 2 (by decide)) (l.code 3 (by decide)) (word_continues 2 (by decide)) (word_noRaise 2 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v2,_,r2,a2,s2⟩ := step2 v1 a1 s1
  have h2 := Recorded.noData (P := P) r2 det a1 (op := listing.op 2)
    (l.code 2 (by decide)) (l.planAt 2 (by decide))
    (word_continues 2 (by decide)).ne (word_noRaise 2 (by decide)) rfl
  have run2 := r1.append r2
  have log2 := h1.append h2
  clear step2 r1 r2 h1 h2 a1 s1
  have mem3Timed := stepLdrUTimed (good) (det) (s₀ := s)
    (g := ((after2 img t)).g) (sp := ((after2 img t)).sp) (fl := ((after2 img t)).fl) (V := ((after2 img t)).V)
    (b := ((baseOf ((after2 img t)).g ((after2 img t)).sp 1 + BitVec.ofInt 64 (0)))) ⟨0,0,1,0⟩ (d3)
    ((l).code 3 (by decide)) ((l).code 4 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (by decide) (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm3) (beq_iff_eq.mpr (span3).aligned)
  have mem3 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after2 img t)) (z := (after3 img t d3)) (rn := 1) (ix := none) (wr := false)
    (size := 4) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after2 img t)).g ((after2 img t)).sp 1 + BitVec.ofInt 64 (0))))
    ((l).planAt 3 (by decide)) (det) ((l).code 3 (by decide))
    (word_continues 3 (by decide)) (word_noRaise 3 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span3) ⟨rfl,(d3),(perm3)⟩ mem3Timed
  obtain ⟨v3,r3,a3,s3,h3⟩ := mem3 v2 a2 s2
  have run3 := run2.append r3
  have log3 := log2.append h3
  clear mem3Timed mem3 run2 r3 log2 h3 a2 s2
  have step4 := stepAddGprTimed good det (s₀ := s) (g := (after3 img t d3).g)
    (sp := (after3 img t d3).sp) (fl := (after3 img t d3).fl) (V := (after3 img t d3).V) (⟨0, 0, 0, 1, 0⟩) (l.code 4 (by decide)) (l.code 5 (by decide)) (word_continues 4 (by decide)) (word_noRaise 4 (by decide)) (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v4,_,r4,a4,s4⟩ := step4 v3 a3 s3
  have h4 := Recorded.noData (P := P) r4 det a3 (op := listing.op 4)
    (l.code 4 (by decide)) (l.planAt 4 (by decide))
    (word_continues 4 (by decide)).ne (word_noRaise 4 (by decide)) rfl
  have run4 := run3.append r4
  have log4 := log3.append h4
  clear step4 run3 r4 log3 h4 a3 s3
  have mem5Timed := stepStrUTimed (good) (det) (s₀ := s)
    (g := ((after4 img t d3)).g) (sp := ((after4 img t d3)).sp) (fl := ((after4 img t d3)).fl) (V := ((after4 img t d3)).V)
    (b := ((baseOf ((after4 img t d3)).g ((after4 img t d3)).sp 1 + BitVec.ofInt 64 (0)))) ⟨0,0,1,0⟩
    ((l).code 5 (by decide)) ((l).code 6 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide))
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    (rfl) (fun h => absurd h (by decide)) (Or.inr (Or.inr (Or.inl rfl))) (perm5).toWriteOK (beq_iff_eq.mpr (span5).aligned)
  have mem5 := ByteAccess.recordAt (scope := P) (s := s)
    (a := (after4 img t d3)) (z := (after5 img t d3)) (rn := 1) (ix := none) (wr := true)
    (size := 4) (off := BitVec.ofInt 64 (0)) (b := ((baseOf ((after4 img t d3)).g ((after4 img t d3)).sp 1 + BitVec.ofInt 64 (0))))
    ((l).planAt 5 (by decide)) (det) ((l).code 5 (by decide))
    (word_continues 5 (by decide)) (word_noRaise 5 (by decide)) rfl
    (rfl) (fun h => absurd h (by decide)) (by decide) (span5) (perm5) mem5Timed
  obtain ⟨v5,r5,a5,s5,h5⟩ := mem5 v4 a4 s4
  have run5 := run4.append r5
  have log5 := log4.append h5
  clear mem5Timed mem5 run4 r5 log4 h5 a4 s4
  exact ⟨v5,run5,a5,s5,log5⟩

end path0

namespace single0
/-- `mrs x1, tpidr_el0`. Only for the joint claim with a variable of the thread. `free`: programs may read the register, `Header.threadReadable` of the statement.
Use it with `RestThread.read`. Behind it, x1 holds the address in the thread register (TPIDR_EL0), and a variable of the thread stands a fixed distance after this address. -/
theorem step {img : Image} {plan : AccessPlan} {E : Env}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (t : StateSnap)
    (free : CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FgtTpidrOff (IsaWitness.Std.Cycle.seeReset s).regs) :
    Claim.Joint.ThreadContract plan E (site img 0) (site img 1)
      (fun u => atSnap s t u ∧ Claim.Joint.ThreadSame s u)
      (fun v => atSnap s ⟨t.g.setIfInBounds 1 (ArmFull.Register.TPIDR_EL0.get s.regs), t.sp, t.fl, t.V⟩ v ∧ Claim.Joint.ThreadSame s v) :=
  Claim.Joint.stepThread 1 (Claim.Joint.threadSite good det (l.planAt 0 (by decide)) (l.code 0 (by decide)) ⟨_, l.code 1 (by decide)⟩ (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel)) (by decide) free

end single0

end CertiFFI.Card.Tests.ThreadEnter.Steps.enter
end
