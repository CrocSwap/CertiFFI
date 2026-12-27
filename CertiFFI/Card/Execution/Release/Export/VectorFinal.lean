/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CheckedVectorShiftCompare
public import IsaWitness.Release.Export.CheckedVectorLoops

open IsaWitness.Release.Export.Faults (checkedVectorLoops checkedVectorShiftCompare formsVectorLoops formsVectorShiftCompare)
open IsaWitness.Release.Export.Faults (CheckedFaults)
public section
namespace CertiFFI.Card.Execution.Release.Export.Faults

/-- Shifts and comparisons use the same error ordering and exception argument
invariants as the dot products and reciprocal estimates. -/
theorem vectorFinal : CheckedFaults (formsVectorShiftCompare ++ formsVectorLoops) :=
  checkedVectorShiftCompare.append checkedVectorLoops

end CertiFFI.Card.Execution.Release.Export.Faults
