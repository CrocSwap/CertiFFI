/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0EpilogueCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0EpilogueCard
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

/-! ### D2049 witness -/

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness in
/-- The hypotheses of `epilogueReady_of_off` hold together at the CT0 witness state `stK true`. -/
theorem epilogueReady_of_off_witness :
    ∃ s : State, Debug.Off s ∧ Debug.UserCtx s ∧ NonSecureCycle s.regs :=
  ⟨stK true, off true, user true, (chip true).nonSecure⟩

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame in
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg) in
/-- **D2049 witness of `DebugOffAgree.debugOff_of_agree`** (ct0's corekeep export) at a real
non-identity pair: `stK true` and the prefix's `pipeReg` write (`bookKeep_pipeReg`: memory, tags
and events kept, registers agree on `debugOffLocs`, `EDSCR`'s `HDE`/`TDA`/`STATUS` kept), at the
closed `SveV1Closed` instances. -/
theorem debugOff_of_agree_witness :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch), IsaWitness.ModelIface.Step.StepFacts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts ∧
      ∃ s t : State, Debug.Off s ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
        Agree IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs s.regs t.regs ∧
        ArmFull.Functions._get_EDSCR_Type_HDE (Exception.edscrB t.regs) =
          ArmFull.Functions._get_EDSCR_Type_HDE (Exception.edscrB s.regs) ∧
        ArmFull.Functions._get_EDSCR_Type_TDA (Exception.edscrB t.regs) =
          ArmFull.Functions._get_EDSCR_Type_TDA (Exception.edscrB s.regs) ∧
        ArmFull.Functions._get_EDSCR_Type_STATUS (Exception.edscrB t.regs) =
          ArmFull.Functions._get_EDSCR_Type_STATUS (Exception.edscrB s.regs) := by
  refine ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch, ?_⟩
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
  have h := bookKeep_pipeReg (stK true)
  exact ⟨inferInstance, inferInstance, stK true, setReg pipeReg () (stK true), off true, h.mem,
    h.tags, h.events, h.agree (by set_option maxRecDepth 30000 in decide), h.hde, h.tda,
    h.status⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0EpilogueCard
