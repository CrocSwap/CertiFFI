/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SystemVisit
public import CertiFFI.Card.Walk.OpStepSys

/-! Keep the exact count and both endpoints at the envelope's system words.
The intervening states need not have restored DIT and SSBS. -/
open IsaWitness.Release.Export.Walk.OpStep (feat_of_rebuildAgree)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.SysOp
open Region OpStep Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.System.Missing11
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

def form : SysOp → Form
  | .sb => System.Sb.form
  | .readDit _ => Mrs.form
  | .writeDit _ => Msr.form
  | .setDit _ | .setSsbs _ => MsrImmediate.form

def feature (s : State) : SysOp → Prop
  | .sb => featureAt s.regs .FEAT_SB = true
  | .setDit _ => featureAt s.regs .FEAT_DIT = true
  | .setSsbs _ => featureAt s.regs .FEAT_SSBS = true
  | _ => True

def after (v : SysSnap) : SysOp → SysSnap
  | .sb => v
  | .readDit rt => {v with g := if rt.toNat < 31 then v.g.setIfInBounds rt.toNat (0#39 +++ v.dit +++ 0#24) else v.g}
  | .writeDit rt => {v with dit := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Release.Export.KitL1.rd64G rt v.g) 24])}
  | .setDit crm => {v with dit := BitVec.access crm 0}
  | .setSsbs crm => {v with ssbs := BitVec.access crm 0}

theorem counted {E : Env} {pc next : BitVec 64} {w : BitVec 32}
    {s₀ s : State} {v : SysSnap} (op : SysOp)
    (good : E.Safe) (det : CodeDet E.code)
    (mem : E.code pc op.word) (nextMem : E.code next w)
    (advance : pc + 4#64 = next) (cf : classifyForm op.word = some op.form)
    (feat : op.feature s₀) (start : At E pc s) (init : atSysSnap s₀ v s) :
    ∃ t, SysRun E 1 s t ∧ At E next t ∧ atSysSnap s₀ (op.after v) t := by
  obtain ⟨pos,u,code,cur⟩ := start
  have eq := det pc u op.word code mem
  subst u
  have enabled : op.feature s := by
    cases op <;> simp only [feature,featureAt,init.2.2.2] at feat ⊢ <;> exact feat
  have cycle : ∃ t, SysPost s t (op.after v).g (op.after v).dit (op.after v).ssbs := by
    have plain := op.plain
    cases op with
    | sb =>
      simp only [after,← init.1.2.1,← init.2.1,← init.2.2.1]
      exact sbStep cur.ready cf rfl plain cur.bt enabled cur.sep
    | readDit rt =>
      simp only [after,← init.1.2.1,← init.2.1,← init.2.2.1]
      exact mrsDitStep rt cur.ready cf rfl plain cur.bt cur.sep
    | setDit crm =>
      simp only [after,← init.1.2.1,← init.2.2.1]
      exact msrImmDitStep crm cur.ready cf rfl plain cur.bt enabled cur.sep
    | setSsbs crm =>
      simp only [after,← init.1.2.1,← init.2.1]
      exact msrImmSsbsStep crm cur.ready cf rfl plain cur.bt enabled cur.sep
    | writeDit rt =>
      have rd : AddSubShift.rd64 rt s.regs = IsaWitness.Release.Export.KitL1.rd64G rt v.g := by
        unfold AddSubShift.rd64 IsaWitness.Release.Export.KitL1.rd64G
        rw [init.1.2.1]
      simp only [after,← init.1.2.1,← init.2.2.1]
      rw [← rd]
      exact msrDitStep rt cur.ready cf rfl plain cur.bt cur.sep
  obtain ⟨t,post⟩ := cycle
  obtain ⟨run,exit⟩ := stepSysNoWriteOfPost good mem nextMem pos cur post
    (by rw [post.pc,pos,advance])
  unfold atSysSnap
  rw [show (op.after v).sp = v.sp by cases op <;> rfl,
      show (op.after v).fl = v.fl by cases op <;> rfl,
      show (op.after v).V = v.V by cases op <;> rfl]
  refine ⟨t,run,exit,⟨init.1.1.trans run.walk,post.gpr,post.sp.trans init.1.2.2.1,
    flagsMatch_of_eq init.1.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2,?_⟩,
    post.dit,post.ssbs,(feat_of_rebuildAgree run.agree).trans init.2.2.2⟩
  intro q hu
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,post.frame q hu.low,init.1.2.2.2.2 q hu]

end CertiFFI.Card.Walk.SysOp
end
