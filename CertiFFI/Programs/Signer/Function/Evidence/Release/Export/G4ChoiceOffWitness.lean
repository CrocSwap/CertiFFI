/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.SpePre
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.PmuOcc
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.ChoiceAgreeOff
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs
@[expose] public noncomputable section
/-!
# IsaWitness.Release.Export.G4ChoiceOffWitness

D2049 witnesses (CT0 T6(3) G4): the CT0 example state `stK true` satisfies `Debug.Off`,
`Debug.UserCtx` and `FEAT_PMUv3_ICNTR = false` at once, so `pmuEvent_keeps_choice` and
`pmuEvent_choice_agreeOff` are inhabited (their conclusions give the `.ok` runs).
`spePre_choice_agreeOff` has a real pair: `stK true` and `stK false` (distinct memory, same
registers and choice state), both with `.ok` runs.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK regs_stK stK_choice stK_occ)

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.G4ChoiceOffWitness
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export

attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts

/-- `FEAT_PMUv3_ICNTR` is not implemented at the CT0 example registers. -/
theorem noIcntr (k : Bool) : featureAt (stK k).regs .FEAT_PMUv3_ICNTR = false := by
  rw [regs_stK]; decide +kernel

/-- `pmuEvent_keeps_choice`'s hypotheses hold together at `stK true`. -/
theorem pmuEvent_keeps_choice_witness : IsaWitness.ModelIface.ModelFacts.ForArch ∧
    ∃ (_ : BitVec 16) (s : State), Debug.Off s ∧ Debug.UserCtx s ∧
      featureAt s.regs .FEAT_PMUv3_ICNTR = false :=
  ⟨inferInstance, 0#16, stK true, LtbCt0Witness.off true, LtbCt0Witness.user true, noIcntr true⟩

/-- `pmuEvent_choice_agreeOff`'s hypotheses hold together on `stK true` and `stK false` (distinct
memory, `stK_ne`). -/
theorem pmuEvent_choice_agreeOff_witness : IsaWitness.ModelIface.ModelFacts.ForArch ∧
    ∃ (_ : BitVec 16) (s₁ s₂ : State),
    Debug.Off s₁ ∧ Debug.Off s₂ ∧ Debug.UserCtx s₁ ∧ Debug.UserCtx s₂ ∧
    featureAt s₁.regs .FEAT_PMUv3_ICNTR = false ∧ featureAt s₂.regs .FEAT_PMUv3_ICNTR = false ∧
    s₁.choiceState = s₂.choiceState ∧ s₁.choiceOcc = s₂.choiceOcc :=
  ⟨inferInstance, 0#16, stK true, stK false, LtbCt0Witness.off true, LtbCt0Witness.off false,
    LtbCt0Witness.user true, LtbCt0Witness.user false, noIcntr true, noIcntr false,
    stK_choice _ _, stK_occ _ _⟩

/-- The two witness states differ (in memory). -/
theorem stK_ne : stK true ≠ stK false := fun he =>
  LtbCt0Witness.limbs_differ (by rw [he])

/-- `spePre_choice_agreeOff`'s hypotheses hold together on `stK true` and `stK false`. -/
theorem spePre_choice_agreeOff_witness : IsaWitness.ModelIface.Step.StepFacts ∧
    ∃ (s₁ s₂ t₁ t₂ : State),
    Debug.Off s₁ ∧ Debug.Off s₂ ∧ Agree SpeQuery.speReads s₁.regs s₂.regs ∧
    s₁.choiceState = s₂.choiceState ∧ s₁.choiceOcc = s₂.choiceOcc ∧
    SPEPreExecution () s₁ = .ok () t₁ ∧ SPEPreExecution () s₂ = .ok () t₂ := by
  obtain ⟨t₁, h₁, -⟩ :=
    _root_.IsaWitness.Std.Debug.Off.spePre_quiet (stK true) (LtbCt0Witness.off true)
  obtain ⟨t₂, h₂, -⟩ :=
    _root_.IsaWitness.Std.Debug.Off.spePre_quiet (stK false) (LtbCt0Witness.off false)
  refine ⟨inferInstance, stK true, stK false, t₁, t₂, LtbCt0Witness.off true,
    LtbCt0Witness.off false, ?_, stK_choice _ _, stK_occ _ _, h₁, h₂⟩
  rw [regs_stK, regs_stK]
  exact fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _

/-- The `ctlReads` entries outside `cyclePubP` are exactly MDCCSR_EL0, `__GIC_Pending`, PMCR_EL0,
PMEVTYPER_EL0, `_PMEVTYPER`, BRBCR_EL1 and BRBCR_EL2 (the list `speReads_avoids_nonPub` and the
G4 report use), checked rather than stated. -/
theorem ctlReads_nonPub_eq :
    IsaWitness.ModelIface.Step.ChoiceAgreeOff.ctlReads.filter
        (fun l => !(IsaWitness.Release.TwoRun.cyclePubP.contains l)) =
      [.bBitVec_64 .MDCCSR_EL0, .bOption_InterruptID .__GIC_Pending, .bBitVec_64 .PMCR_EL0,
        .bVector_BitVec_64_32 .PMEVTYPER_EL0, .bVector_BitVec_32_31 ._PMEVTYPER,
        .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2] := by
  decide

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.G4ChoiceOffWitness
end
