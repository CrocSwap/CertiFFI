/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformChip
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Walk.Regime
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Chip.Export.DeploymentFacts

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Regime IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Leak.WalkRegime
open ArmFull.Functions
set_option autoImplicit false

/-- B34. Compute EL20 using the selected processor and HCR and SCR bits at
the endpoint, without taking the output of TranslationRegime as an input. -/
theorem hostAt {s : State} (m : MatchesChipFull gb10 s.regs)
    (el : s.regs.PSTATE.EL = EL0)
    (ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1)
    (e2h : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) = 1#1)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1)
    (irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1) :
    HostCfg (seeReset s) := by
  refine ⟨?_, tge, irq⟩
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  let q := seeReset s
  have live := (entryCore s m).intCfg.1
  have h3 := (entryCore s m).el3
  have mq := matchedAtReset (s := s) m
  have h2 : haveEL q.regs EL2 = true := by
    change (featureAt q.regs .FEAT_AA64EL2 || featureAt q.regs .FEAT_AA32EL2) = true
    rw [gb10Feat mq .FEAT_AA64EL2 true (fun i => by unfold core; split <;> rfl)] <;> rfl
  have vhe := gb10Feat mq .FEAT_VHE true (fun i => by unfold core; split <;> rfl)
  have h64 : haveAArch64 q.regs = true := by
    unfold haveAArch64
    rw [live.1] <;> rfl
  have hns : _get_SCRType_NS (scrGen q.regs) = 1#1 := by
    unfold scrGen
    rw [h64, if_pos rfl]
    exact ns
  have enabled : el2EnabledR q.regs = true := by
    unfold el2EnabledR
    rw [h2, h3, hns] <;> rfl
  have off2 : haveAArch32EL q.regs EL2 = false := live.2.2.1.2.1
  have off3 : haveAArch32EL q.regs EL3 = false := live.2.2.1.2.2
  have u2 : elUsingR EL2 q.regs = false := by unfold elUsingR; rw [off2] <;> rfl
  have u3 : elUsingR EL3 q.regs = false := by unfold elUsingR; rw [off3] <;> rfl
  have host : host0R q.regs = true := by
    have e : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get q.regs) = 1#1 := e2h
    have t : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get q.regs) = 1#1 := tge
    unfold host0R
    rw [vhe, u2, enabled, e, t] <;> rfl
  have hel : q.regs.PSTATE.EL = EL0 := el
  have hn : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get q.regs) = 1#1 := ns
  rw [runVal_regime q live.2.2.2.2.1]
  unfold regimeV secV
  rw [hel, h3, u3, host, hn] <;> rfl

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
