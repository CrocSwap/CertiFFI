/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.SimdStruct
public import IsaWitness.Cycle.Export.UserLaneFacts
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureAbortPc
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureEntryMult
public import OSWitness.Deploy.Execution.StructureEntrySimdStruct

/-!
# [X] User Lane L5A PR2 (`M3`) exports (D1048)

Exports `StructureCollision`, `StructureAbortPc`, `StructureEncodingsMult`,
`StructureEntryMult` (all 8 multiple-structure loads), `LaneOrderAlgebra`,
`LaneSplitPrefix`, and `StructureEntrySimdStruct` (`UserSimdStructFacts` instance).
-/

open OSWitness.Deploy.Execution.Proof.Lanes (laneTripleOutcome_of_ec24 laneTripleOutcome_of_structureEntry userSimdStructFacts_inst)
open OSWitness.Deploy.Execution.Assumptions
namespace CertiFFI.Card.Execution.Cycle.Export.SimdStructL5AP2
open IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Lanes (
  fin_pigeonhole
  bitVec_pigeonhole
  ec24_pair_collision
  laneSplitPrefix_of_btype
  laneSplitPrefixRegs
)
export OSWitness.Deploy.Execution.Proof.Lanes (laneTripleOutcome_of_ec24 laneTripleOutcome_of_structureEntry userSimdStructFacts_inst)
end

end CertiFFI.Card.Execution.Cycle.Export.SimdStructL5AP2
