/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunS3

/-!
# `Cycle.Export.StepSplit`: step safety plus oracle progress give the step facts (Doug D1746)

Proves `Cycle.StepSplitGivesFacts`: `StepSafe` (every `.instr` cycle keeps the invariant and moves
toward `ret`), `StepProg` (under the oracle `Q`, a next cycle exists) and `OracleKept` (cycles keep
`Q`) give `StepFacts` for `I ∧ Q`, so `entryToReturn` applies to the oracle-conditional card.
-/

public section
open IsaWitness.Std.Cycle
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

theorem stepSplitGivesFacts : StepSplitGivesFacts := by
  intro real _ inv I inRegion rank ret Q hS hP hK pc s hreg hpc hIQ
  obtain ⟨hI, hQ⟩ := hIQ
  obtain ⟨t, ht⟩ := hP pc s hreg hpc hI hQ
  obtain ⟨hIt, hor⟩ := hS pc s t hreg hpc hI ht
  exact ⟨t, ht, ⟨hIt, hK s t ht hQ⟩, hor⟩

end CertiFFI.Card.Rules.Std.Cycle
