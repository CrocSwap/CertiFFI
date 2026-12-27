/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Handlers

/-! After an actual data abort the saved state is the cycle input's
user view. Any changed data comes from the low half already mirrored
at the reference instruction end. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate hiding userRegs
open IsaWitness.Std.UserView IsaWitness.Std.ArchFacts
open IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FaultProjection
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false

variable {P : VA → Prop} {s ref b r last a t z : State} {e : exception}

theorem CallFault.finish (fault : CallFault P s ref b r last a e t)
    (mem : a.mem = b.mem) (first : InputFrame s b) (tab : Tables s)
    (host : ∀ v c, cfgAt s v = some c → c.regime = .Regime_EL20)
    (save : SaveFeatures b) (it : Register.ShouldAdvanceIT.get b.regs = false)
    (endRef : EndOfInstructionPost last z) :
    e = .Error_ExceptionTaken () ∧
    ∃ u, userEnd t = .ok () u ∧ u.regs.PSTATE.EL ≠ 0#2 ∧ Saved s u ∧
      WalkFrame s u ∧ Mirrors P s ref s.mem u.mem z.mem := by
  obtain ⟨⟨see,g⟩,err,mid,c,acc,v,_,abort,mode,regs,frame,mirror⟩ := fault
  have cfg : ∀ v, cfgAt a v = cfgAt b v := fun v =>
    (IsaWitness.Std.Translate.Proof.cfgAt_regs_only
      (IsaWitness.Std.Kit.Closure.WKeep.W Register.SEE see b) a v g).trans
      (IsaWitness.Std.UserView.SeeScope.cfgAt_See b see v)
  have walk := (first.walks.retarget cfg mem).trans frame
  have regime := host v c ((walk.cfg v).symm.trans abort.1.cfg)
  have eq := regs.trans g
  have saved : SaveFeatures mid := by
    constructor <;> rw [eq]
    · exact save.el
    · exact save.dit
    · exact save.ssbs
    · exact save.bti
  obtain ⟨u,done,proj,after,kept⟩ := finishDataAbort abort mode (walk.tables tab) regime saved
    (by rw [eq]; exact it) abort.2.2.2.1.2
  have same : userRegs b = userRegs mid := by
    unfold userRegs IsaWitness.Std.UserView.projRegs
    rw [eq]
    rfl
  refine ⟨err,u,done,proj.1,savedOf (first.regs.trans same) (regsOfSaved saved.el proj),
    walk.trans after,?_⟩
  rintro q ⟨x,lo,tr⟩ diff
  have pre := first.dataByte x q lo tr
  have post := kept q ⟨x,lo,(walk.translated_iff x q).mpr tr⟩
  have changed : a.mem.get? q ≠ mid.mem.get? q := by
    rw [mem,pre,← post]
    exact diff
  obtain ⟨y,hy,low,pa,p,val,pb,left,right⟩ := mirror q ⟨x,lo,tr⟩ changed
  exact ⟨y,hy,low,pa,p,val,pb,post.trans left,by rw [endRef.memPreserved]; exact right⟩

end CertiFFI.Card.Interrupt
end
