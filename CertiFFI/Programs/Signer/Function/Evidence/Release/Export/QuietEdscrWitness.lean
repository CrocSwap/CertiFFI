/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.QuietOff
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.Pmu
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.SpePre
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-!
# D2049 witnesses for `ModelIface.Arch.QuietEdscr` (CT0 T6 (3) gap G2)

Real runs at the CT0 witness state `stK k` (which is `Debug.Off` and `Debug.UserCtx`):
`PMUEvent PMU_EVENT_INST_SPEC`, `PMUEvent PMU_EVENT_INST_RETIRED` and `SPEPreExecution` each
reach `.ok` (from the quiet facts `pmu_quiet` / `spePre_quiet` at the closed model facts). So the
hypothesis of each `QuietEdscr` theorem holds, at a `Debug.Off` state; for `pmuEvent_keeps_off` /
`spePre_keeps_off` the closed instances are supplied and the final state is `Debug.Off`.
-/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std (State)

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.QuietEdscrWitness
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

private abbrev hF : IsaWitness.ModelIface.ModelFacts.ForArch :=
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch

private theorem pmu_run (k : Bool) (ev : BitVec 16) :
    ∃ t, (PMUEvent ev : SailM Unit) (LtbCt0Witness.stK k) = .ok () t := by
  obtain ⟨t, h, -⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.Pmu.Facts.pmu_quiet (hMF := hF)
      (LtbCt0Witness.stK k)   (LtbCt0Witness.off k) (LtbCt0Witness.user k) ev
  exact ⟨t, h⟩

/-- **D2049 witness of `pmuEvent_edscr` / `pmuEvent_edscrB`**: `PMUEvent PMU_EVENT_INST_SPEC`
reaches `.ok` at `stK true`, a `Debug.Off` user state. -/
theorem pmuEvent_edscr_witness :
    ∃ (ev : BitVec 16) (s t : State), (PMUEvent ev : SailM Unit) s = .ok () t ∧
      IsaWitness.Std.Debug.Off s ∧ IsaWitness.Std.Debug.UserCtx s :=
  let ⟨t, h⟩ := pmu_run true PMU_EVENT_INST_SPEC
  ⟨_, _, t, h, LtbCt0Witness.off true, LtbCt0Witness.user true⟩

/-- `PMUEvent PMU_EVENT_INST_RETIRED` reaches `.ok` at `stK true`. -/
theorem pmuEvent_retired_witness :
    ∃ (s t : State), (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) s = .ok () t ∧
      IsaWitness.Std.Debug.Off s ∧ IsaWitness.Std.Debug.UserCtx s :=
  let ⟨t, h⟩ := pmu_run true PMU_EVENT_INST_RETIRED
  ⟨_, t, h, LtbCt0Witness.off true, LtbCt0Witness.user true⟩

/-- **D2049 witness of `spePre_edscr` / `spePre_edscrB`**: `SPEPreExecution` reaches `.ok` at
`stK true`, a `Debug.Off` state. -/
theorem spePre_edscr_witness :
    ∃ (s t : State), (SPEPreExecution () : SailM Unit) s = .ok () t ∧
      IsaWitness.Std.Debug.Off s := by
  obtain ⟨t, h, -⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts.spePre_quiet
      (hMF := hF) (LtbCt0Witness.stK true) (LtbCt0Witness.off true)
  exact ⟨_, t, h, LtbCt0Witness.off true⟩

/-- **D2049 witness of `pmuEvent_keeps_off` at the closed model facts**: `PMUEvent
PMU_EVENT_INST_SPEC` runs to `.ok` from `stK true` (`Debug.Off`), and the final state is
`Debug.Off`. -/
theorem pmuEvent_keeps_off_witness :
    ∃ (ev : BitVec 16) (s t : State), IsaWitness.Std.Debug.Off s ∧
      (PMUEvent ev : SailM Unit) s = .ok () t ∧ IsaWitness.Std.Debug.Off t :=
  let ⟨t, h⟩ := pmu_run true PMU_EVENT_INST_SPEC
  ⟨_, _, t, LtbCt0Witness.off true, h,
    @CertiFFI.Card.Rules.Release.Export.QuietOff.pmuEvent_keeps_off hF
      CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
      CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config _ _ _
      (LtbCt0Witness.off true) h⟩

/-- **D2049 witness of `spePre_keeps_off` at the closed model facts.** -/
theorem spePre_keeps_off_witness :
    ∃ (s t : State), IsaWitness.Std.Debug.Off s ∧
      (SPEPreExecution () : SailM Unit) s = .ok () t ∧ IsaWitness.Std.Debug.Off t := by
  obtain ⟨t, h, -⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts.spePre_quiet
      (hMF := hF) (LtbCt0Witness.stK true) (LtbCt0Witness.off true)
  exact ⟨_, t, LtbCt0Witness.off true, h,
    @CertiFFI.Card.Rules.Release.Export.QuietOff.spePre_keeps_off hF
      CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
      CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config _ _
      (LtbCt0Witness.off true) h⟩

/-- **D2049 joint witness of `QuietOff.pmuEvent_keeps_off`** (its generated joint type). -/
theorem pmuEvent_keeps_off_joint :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch), IsaWitness.ModelIface.Step.StepFacts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts ∧
      ∃ (ev : BitVec 16) (s t : State), IsaWitness.Std.Debug.Off s ∧
        (PMUEvent ev : SailM Unit) s = .ok () t :=
  let ⟨t, h⟩ := pmu_run true PMU_EVENT_INST_SPEC
  ⟨hF, CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config, _, _, t,
    LtbCt0Witness.off true, h⟩

/-- **D2049 joint witness of `QuietOff.spePre_keeps_off`.** -/
theorem spePre_keeps_off_joint :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch), IsaWitness.ModelIface.Step.StepFacts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts ∧
      ∃ (s t : State), IsaWitness.Std.Debug.Off s ∧
        (SPEPreExecution () : SailM Unit) s = .ok () t := by
  obtain ⟨s, t, h0, h, -⟩ := spePre_keeps_off_witness
  exact ⟨hF, CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config, s, t, h0, h⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.QuietEdscrWitness
