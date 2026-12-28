/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunMemoryEvents
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
public import IsaWitness.Release.Export.TwoRunMemReadAlignedWH
public import IsaWitness.Release.Export.TwoRunStpWord
public import IsaWitness.Release.Export.TwoRunScalarStore
public import IsaWitness.Release.Export.SvebLdpRead
public import IsaWitness.Release.Export.TwoRunMemWriteWH

/-! Aligned scalar reads and private stores, including a W pair spanning two quantities. -/
open IsaWitness.Release.TwoRun (writeRelated)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

theorem StpWord.writeEvents8_4 : IsaWitness.Release.TwoRun.StpWord.LaneEvents 8 4 := by
  intro L s t va acc lo walk h k priv ws wt gpr plain align a b
  exact PrivateWrite.pair8_4 (writeRelated lo walk h k) h.tables priv ws wt gpr plain align a b

end CertiFFI.Card.Rules.Release.TwoRun
end
