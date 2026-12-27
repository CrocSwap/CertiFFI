/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.MachineProfile
import IsaWitness.Forms.Export.InstructionFacts.Common.Data0

open IsaWitness.Release.Export.Assumptions (ChipPremises)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Release IsaWitness.ModelIface
open IsaWitness.Std.Translate (cfgAt runVal)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm agree_of_frames)
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem templateReset (s : State) : Template s (resetSeeV42 s) := by
  refine ⟨?_,rfl⟩
  have see : ∀ l ∈ templateFields, ∀ w ∈ IsaWitness.Forms.Impl.BtiStep.seeFootprint,
      w.overlaps l = false := by decide +kernel
  intro l hl
  have reset : Agree [l] s.regs (resetSeeV42 s).regs :=
    agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames (-1)) (see l hl) s.regs
  exact agree_symm reset l (.head _)

theorem MachineProfile.ofEntry {s : State}
    (chip : ChipPremises (resetSeeV42 s)) (os : OsMaintainedPremises (resetSeeV42 s))
    (run : IsaWitness.Release.Export.S3RebuildStart.EntryRun (resetSeeV42 s))
    (host : runVal (TranslationRegime EL0) (resetSeeV42 s) = some .Regime_EL20)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get (resetSeeV42 s).regs) = 1#1)
    (irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get (resetSeeV42 s).regs) = 0#1)
    (dit : featureAt s.regs .FEAT_DIT = true) (ssbs : featureAt s.regs .FEAT_SSBS = true)
    (bti : featureAt s.regs .FEAT_BTI = true)
    (next : Register.BTypeNext.get (resetSeeV42 s).regs = 0#2) :
    MemModel.Bridge.EL0.EL0 s ∧ MachineProfile s s := by
  have regime : ∀ v d, cfgAt (resetSeeV42 s) v = some d → d.regime = .Regime_EL20 := by
    intro v d cfg
    obtain ⟨_,h⟩ := Arch.ArchFacts.Translate.Internal.Facts.Facts.cfgAt_facts
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) cfg
    exact Option.some.inj (h.regime.symm.trans host)
  have early := EarlyControls.ofEntry chip os run tge irq dit ssbs bti
  refine ⟨⟨run.el0,run.aarch64,os.debugOff.speIdle,?_⟩,
    ⟨⟨templateReset s,guardEntry s,upperBlocked chip.nonSecure.1 os.software.e0pd1,
      fun v d cfg => regime v d (((WalkFrame.reset s).cfg v).trans cfg),?_,next⟩,
      early,os.dataBacked,os.memCfg⟩⟩
  · have h := os.software.atoms (.sys64 .PMBLIMITR_EL1 0 1 0#1) (by simp [kernelMaintainedCfgAtoms])
    simp only [Atom.holds,beq_iff_eq] at h
    exact h
  · intro v d _ cfg
    rw [cfg]
    rfl

end CertiFFI.Card.Interrupt
end
