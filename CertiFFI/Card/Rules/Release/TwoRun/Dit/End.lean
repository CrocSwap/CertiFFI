/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.L4.IrqNoDataV3
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.EndDefs
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Execute
open IsaWitness.Release.Export.SveV1Closed (step_S3SyncEnd step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 8192
attribute [local instance] step_StepFacts step_UserEndFrame step_S3SyncEnd

theorem controls (o : Op) (s : State) : Controls s.regs (o.result s).regs := by
  cases o with
  | save t =>
    simp only [Op.result, Forms.AddSubShift.writeX64]
    split <;> constructor <;> rfl
  | setBit _ => constructor <;> rfl
  | restore _ | flags _ =>
    simp only [Op.result, setFlags, setDit, writes, SysTable.Dit.skip_regs]
    constructor <;> rfl

theorem retire (o : Op) (s : State) (h : Ready o s) (he : EndReady s) :
    ∃ t, Retired o s t := by
  let v := o.result s
  have c : Controls s.regs v.regs := controls o s
  have idle : Register.SPESampleInFlight.get v.regs = false := c.spe.trans h.off.speIdle
  have hf : ∀ f, featureAt v.regs f = featureAt s.regs f := by
    intro f
    unfold featureAt
    rw [c.feature]
  have route : Register.ShouldAdvanceSS.get v.regs = true →
      featureAt v.regs .FEAT_RME = false ∧ haveEL v.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get v.regs) = 1#1 ∧
      noAArch32Above v.regs ∧ featureAt v.regs .FEAT_AA64EL0 = true ∧
      (v.regs.PSTATE.EL = EL2 → SimdAccess.el2At v.regs = true) ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get v.regs) = 0#1 := by
    intro hs
    obtain ⟨rme, el3, ns⟩ := he.route (c.ss.symm.trans hs)
    have bank : Register.SCR_EL3.get v.regs = Register.SCR_EL3.get s.regs :=
      congrFun c.bank _
    have md : Register.MDSCR_EL1.get v.regs = Register.MDSCR_EL1.get s.regs :=
      congrFun c.bank _
    rw [hf, hf, bank, md, c.el, h.user.el0]
    exact ⟨rme, by simpa only [haveEL, hf] using el3, ns,
      by simpa only [noAArch32Above, hf] using h.user.noAArch32Above,
      h.user.aa64el0, by intro heq; contradiction, h.off.mdscr.1⟩
  obtain ⟨t, fin, _⟩ := S3SyncEnd.Facts.syncEnd_of_epilogueReady v idle route
    (c.it.trans he.noIT) (.inl (c.enc.trans he.enc))
  have ag : ∀ l : Loc, (∀ w ∈ InstrFrame.endFp, w.overlaps l = false) →
      Agree [l] v.regs t.regs := fun l hl =>
    UserEndFrame.Facts.userEnd_agree v t idle route fin.1 l fun w hw =>
      hl w (List.mem_append_right _ hw)
  have q := quiet o s
  refine ⟨t, fin, ?_, ?_, fin.2.1.memPreserved.trans q.2.1, fin.2.1.tagsPreserved.trans q.2.2,
    gpr_of_endAgree ag, (extraKept_of_endAgree ag).2.1,
    CertiFFI.Card.Rules.Release.Export.KitL1.nzcv_of_endAgree ag⟩
  · have hb : Register.__BranchTaken.get v.regs = false := (control o s).2.trans he.straight
    rw [fin.2.1.pcAdvance, hb]
    simp only [Bool.false_eq_true, ↓reduceIte, v, (control o s).1]
  · have ev := IsaWitness.ModelIface.Step.Export.UserCycleEvents.userEnd_events
      (s := v) (t := t) idle fin.1
    simp [Leak.eventDelta, ev.trans q.1]

end CertiFFI.Card.Rules.Release.TwoRun.Dit
