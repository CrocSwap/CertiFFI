/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.CheckedVectorShiftCompare
public import CertiFFI.Card.Execution.Release.Export.CheckedVectorLoops

public section
namespace CertiFFI.Card.Execution.Release.Export.Faults

/-- Shifts and comparisons use the same error ordering and exception argument
invariants as the dot products and reciprocal estimates. -/
theorem vectorFinal : CheckedFaults (formsVectorShiftCompare ++ formsVectorLoops) :=
  checkedVectorShiftCompare.append checkedVectorLoops

end CertiFFI.Card.Execution.Release.Export.Faults
