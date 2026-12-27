/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Proof.Structure.LaneTripleCycle

/-!
# [X] User Lane L5D PR3 (`M3` A40): `LaneTripleCycle` exports (D1135)

Exports the D393 LD3 cycle theorem (`laneTriple_cycle_universal`), tightness/refutation witnesses
(`laneTriple_refutes_entryOffsetFP`, `laneTriple_refutes_laneAgree0`,
`laneTriple_forces_structureEntry`), `ld3Count` `2^128`-fiber lower bound
(`laneTriple_ld3Count_fiber`), and concrete `0xff0 -> 0xff8 -> 0x1000` read-order inversion
(`laneTriple_readOrder_0xff0`).
-/

open IsaWitness.Release.Export.Proof.Structure (laneTriple_ld3Count_fiber laneTriple_refutes_entryOffsetFP laneTriple_refutes_laneAgree0)
namespace CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DCycle
open IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

public section
export CertiFFI.Card.Execution.Proof.Structure (laneTriple_cycle_universal laneTriple_forces_structureEntry laneTriple_readOrder_0xff0)
export IsaWitness.Release.Export.Proof.Structure (laneTriple_refutes_entryOffsetFP laneTriple_refutes_laneAgree0 laneTriple_ld3Count_fiber)
end

end CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DCycle
