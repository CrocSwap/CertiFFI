/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedCount
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.ReplayAccess

/-! Count and record the load at the old base. The post-index displacement
updates the base in the output snapshot only. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.LoadPost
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

theorem one {op : Listing.Op} {P Q : State → Prop}
    (placed : plan pc = some (op,align)) (encoded : op.encode = w)
    (det : CodeDet E.code) (code : E.code pc w) (step : Timed 1 E pc nextPC P Q)
    (row : ∀ p : RunStep, P p.pre → Q p.post → E.code p.pre.regs._PC op.encode →
      Cursor E.code p.pre p.pre.regs._PC op.encode → Retired E scope p op align) :
    RecordedContractN plan E scope 1 pc nextPC P Q := by
  intro s start pre
  refine recordTimed (n := 1) (pc := fun j => if j = 0 then pc else nextPC)
    (inv := fun j => if j = 0 then P else Q) (word := fun _ => w) (op := fun _ => op)
    (align := fun _ => align) ?_ (fun _ _ => encoded) det ?_ start pre ?_ (by decide) ?_
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact placed
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact code
  · intro j hj le
    obtain rfl : j = 1 := by omega
    exact step
  · intro j hj p _ _
    obtain rfl : j = 0 := by omega
    exact row p

theorem step (good : E.Safe) (det : CodeDet E.code)
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : VA}
    {fl : Option (BitVec 4)} {V : Bytes} {b : VA}
    (x : LdrImmPost.Fields) (d : BitVec (dbytes (LdrImmPost.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmPost.form)
    (enc : LdrImmPost.encode x = w) (hov : LdrImmPost.overlap x = false)
    (addr : baseOf g sp x.Rn = b) (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmPost.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmPost.dsz x)) d)
    (placed : plan pc = some (.ldrPost x,align)) (positive : 0 < align)
    (span : SpanAt scope b (dbytes (LdrImmPost.dsz x)) align) :
    RecordedContractN plan E scope 1 pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat = 31 then g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPost.dsz x) (LdrImmPost.regsz x) false (Sail.BitVec.castWidth d))
         else (g.setIfInBounds x.Rt.toNat
            (loadVal (LdrImmPost.dsz x) (LdrImmPost.regsz x) false (Sail.BitVec.castWidth d))).setIfInBounds
            x.Rn.toNat (b + LdrImmPost.offset x))
        (if x.Rn.toNat = 31 then b + LdrImmPost.offset x else sp) fl V) := by
  refine one placed enc det mem (stepLdrPostNormalTimed good det x d mem nextMem hw nr
    hnext cf enc hov addr hsp sz read) ?_
  intro p pre post code cur
  refine ⟨code,cur,?_,?_,?_⟩
  · change (LdrImmPost.encode x).extractLsb' 12 20 ≠ _
    rw [enc]
    exact hw.ne
  · change IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (LdrImmPost.encode x) = true
    rw [enc]
    exact nr
  · change Access.Valid E scope p ⟨x.Rn,0,dbytes (LdrImmPost.dsz x),false,none⟩ align
    refine ⟨by rw [pre.2.2.1]; exact hsp,positive,?_,?_⟩
    · change SpanAt scope (baseOf p.pre.regs.gpr p.pre.regs.SP_EL0 x.Rn + 0#64) _ _
      rw [pre.2.1,pre.2.2.1,addr,BitVec.add_zero]
      exact span
    · change Access.Read p (baseOf p.pre.regs.gpr p.pre.regs.SP_EL0 x.Rn + 0#64) _
      rw [pre.2.1,pre.2.2.1,addr,BitVec.add_zero]
      exact readOfSnapshots span pre post read

end CertiFFI.Card.Entry.CallSafety.LoadPost
end
