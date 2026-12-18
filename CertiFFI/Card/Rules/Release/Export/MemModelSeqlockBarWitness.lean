/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelSeqlockBarWitnessDefs
public import CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
@[expose] public section
/-!
# Witness for `conformsRunMTA_of_bar` (Lane CO, D2049 W5)

`ConformsRunMTBarSail C Exec` holds for `Exec` = "the run is the seqlock witness run (in
`SailRunB` form) with its thread map". So `conformsRunMTA_of_bar` applies to a satisfiable
premise, and its conclusion `ConformsRunMTA C (RunOfMT Exec)` is instantiated (`conformsRunMTA`).
The `SailRunB` steps carry the witness run's cycles; each cycle's start state `s0` is arbitrary
(the premise reads only `toBridge`, which drops it), fixed here to `default`.
-/
open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelRunB
open CertiFFI.Card.Rules.Release.Export.MemModelRunB.SailRunB
open CertiFFI.Card.Rules.Release.Export.MemModelRunB.SailStepB
open CertiFFI.Card.Rules.Release.Export.MemModelRunMT
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunAgent
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunStep
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open CertiFFI.Card.Rules.Std.MemModel.Conformance.AtomicAgent
namespace CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness.Bar
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export.MemModelRunB CertiFFI.Card.Rules.Release.Export.MemModelRunMT
open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness

theorem runB_toBridge : runB.toBridge = run := rfl

/-- **W5**: the barrier-form C2 premise holds for `Exec`, for every chip configuration. -/
theorem conformsBar (C : ChipMemConfig) : ConformsRunMTBarSail C Exec := by
  rintro R t ⟨rfl, rfl⟩
  exact ⟨ex, realizes C.variant, consistent C.variant, blocks C.variant⟩

/-- `conformsRunMTA_of_bar` instantiated: its conclusion holds for the witness run family. -/
theorem conformsRunMTA (C : ChipMemConfig) : Conformance.ConformsRunMTA C (RunOfMT Exec) :=
  conformsRunMTA_of_bar C Exec (conformsBar C)

/-- `Exec` is inhabited: the premise is not vacuous. -/
theorem exec_runB : Exec runB thr := ⟨rfl, rfl⟩

end CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness.Bar
