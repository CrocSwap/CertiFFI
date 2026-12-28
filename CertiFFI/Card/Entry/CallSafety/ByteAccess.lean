/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoadPost
public import CertiFFI.Card.Entry.ReachedAccess
public import CertiFFI.Card.Walk.OpStepIndexed
public import CertiFFI.Card.Walk.ByteResult
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.ReplayAccess

/-! Record a timed memory access using its effective address in the pre-state. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.ByteAccess
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

variable {plan : AccessPlan} {scope : VA → Prop} {align : Nat} {E : Env}
  {pc nextPC : VA} {w nextW : BitVec 32}

variable {op : Listing.Op} {s : State} {a z : StateSnap} {rn : BitVec 5}
  {ix : Option (BitVec 5)} {b : VA}

def indexedEffective (a : StateSnap) (rn : BitVec 5) (off : VA) (ix : Option AccessIndex) :=
  baseOf a.g a.sp rn + match ix with
    | none => off
    | some j => j.offset a.g

theorem recordIndexed {ix : Option AccessIndex} {off : VA} {size : Nat} (placed : plan pc = some (op,align)) (det : CodeDet E.code)
    (code : E.code pc op.encode) (hw : Continues op.encode)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true)
    {wr : Bool} (sh : shape op = .memory ⟨rn,off,size,wr,ix⟩)
    (addr : indexedEffective a rn off ix = b) (stack : stackOK a.sp rn)
    (positive : 0 < align) (span : SpanAt scope b size align)
    (perm : if wr then WriteNormalOK E s b size else
      z.V = a.V ∧ ∃ d, ReadOK s a.V b size d)
    (step : Timed 1 E pc nextPC (atSnap s a) (atSnap s z)) :
    RecordedContractN plan E scope 1 pc nextPC (atSnap s a) (atSnap s z) := by
  refine LoadPost.one placed rfl det code step ?_
  intro p pre post mem cur
  refine ⟨mem,cur,hw.ne,RetrySafe.of_word nr,?_⟩
  rw [sh]
  change Entry.Access.Valid E scope p ⟨rn,off,size,wr,ix⟩ align
  have eq : Entry.Access.addr ⟨rn,off,size,wr,ix⟩ p.pre = b := by
    unfold Entry.Access.addr
    rw [pre.2.1, pre.2.2.1]
    exact addr
  refine ⟨by change stackOK p.pre.regs.SP_EL0 rn; rw [pre.2.2.1]; exact stack,positive,?_,?_⟩
  · rw [eq]
    exact span
  · rw [eq]
    cases wr with
    | true => exact WriteNormalOK.atReached perm pre
    | false =>
      change z.V = a.V ∧ ∃ d, ReadOK s a.V b size d at perm
      obtain ⟨same,d,rd⟩ := perm
      unfold atSnap at post
      rw [same] at post
      exact readOfSnapshots span pre post rd

def effective (a : StateSnap) (rn : BitVec 5) (off : VA) (ix : Option (BitVec 5)) :=
  baseOf a.g a.sp rn + match ix with
    | none => off
    | some rm => IsaWitness.Release.Export.KitL1.rd64G rm a.g

theorem recordAt {off : VA} {size : Nat} (placed : plan pc = some (op,align)) (det : CodeDet E.code)
    (code : E.code pc op.encode) (hw : Continues op.encode)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true)
    {wr : Bool} (sh : shape op = .memory ⟨rn,off,size,wr,ix.map AccessIndex.reg⟩)
    (addr : effective a rn off ix = b) (stack : stackOK a.sp rn)
    (positive : 0 < align) (span : SpanAt scope b size align)
    (perm : if wr then WriteNormalOK E s b size else
      z.V = a.V ∧ ∃ d, ReadOK s a.V b size d)
    (step : Timed 1 E pc nextPC (atSnap s a) (atSnap s z)) :
    RecordedContractN plan E scope 1 pc nextPC (atSnap s a) (atSnap s z) := by
  refine recordIndexed placed det code hw nr sh ?_ stack positive span perm step
  cases ix <;> exact addr

def address (a : StateSnap) (rn : BitVec 5) (ix : Option (BitVec 5)) :=
  baseOf a.g a.sp rn + match ix with
    | none => 0
    | some rm => IsaWitness.Release.Export.KitL1.rd64G rm a.g

theorem record (placed : plan pc = some (op,align)) (det : CodeDet E.code)
    (code : E.code pc op.encode) (hw : Continues op.encode)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true)
    {wr : Bool} (sh : shape op = .memory ⟨rn,0,1,wr,ix.map AccessIndex.reg⟩)
    (addr : address a rn ix = b) (stack : stackOK a.sp rn)
    (positive : 0 < align) (span : SpanAt scope b 1 align)
    (perm : if wr then WriteNormalOK E s b 1 else
      z.V = a.V ∧ ∃ d, ReadOK s a.V b 1 d)
    (step : Timed 1 E pc nextPC (atSnap s a) (atSnap s z)) :
    RecordedContractN plan E scope 1 pc nextPC (atSnap s a) (atSnap s z) :=
  recordAt (ix := ix) (off := 0) (size := 1) placed det code hw nr sh addr stack positive span perm step

/-- Keep the unscaled byte store symbolic across the timed and recorded steps.
The address is computed in the incoming snapshot, including when Rn = SP. -/
def storeByte (pre : StateSnap) (x : Sturb.Fields) (addr : VA) : StateSnap :=
  ⟨pre.g, pre.sp, pre.fl, patch pre.V addr 1 (fun j =>
    (Sail.BitVec.castWidth (m := 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 8 x.Rt (IsaWitness.Release.Export.KitL1.onGpr pre.g))).extractLsb' (8 * j) 8)⟩

theorem recordSturb (good : E.Safe) (det : CodeDet E.code) (x : Sturb.Fields)
    (placed : plan pc = some (.sturb x, align))
    (code : E.code pc (Sturb.encode x)) (next : E.code nextPC nextW)
    (hw : Continues (Sturb.encode x))
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Sturb.encode x) = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm (Sturb.encode x) = some Sturb.form)
    {off : VA} (offset : Sturb.offset x = off)
    (addr : baseOf a.g a.sp x.Rn + off = b) (stack : stackOK a.sp x.Rn)
    (positive : 0 < align) (span : SpanAt scope b 1 align)
    (perm : WriteNormalOK E s b 1) :
    RecordedContractN plan E scope 1 pc nextPC (atSnap s a) (atSnap s (storeByte a x b)) := by
  subst off
  have one : dbytes (Sturb.dsz x) = 1 := by unfold Sturb.dsz dbytes; decide
  refine recordAt (a := a) (z := storeByte a x b) (op := .sturb x) (rn := x.Rn)
    (ix := none) (off := Sturb.offset x) (wr := true) (size := 1)
    placed det code hw nr ?_ addr stack positive span perm ?_
  · rw [shape, one] <;> rfl
  · have wr : WriteOK E s b (dbytes (Sturb.dsz x)) := by
      rw [one]
      exact perm.toWriteOK
    have step := stepSturbTimed (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V)
      good det x code next hw nr hnext cf rfl addr stack wr
    rw [one] at step
    exact step

end CertiFFI.Card.Entry.CallSafety.ByteAccess
end
