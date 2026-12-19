/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Structure.LaneTripleStart

/-!
# [X] User Lane L5D PR2 (`M3` A40): `LaneTripleStart` exports (D1135)

Exports `setVLow`, `tripleStart`, `tripleStartLo64`, `LaneAgree [0, 1]` preservation, scalar/mem
invariance, and `BitVec 128 × BitVec 128` / `BitVec 64 × BitVec 64` injectivity.
-/

namespace CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DStart
open IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Structure (
  setVLow
  tripleStart
  tripleStart_vlow0
  tripleStart_vlow1
  tripleStart_vlow_other
  tripleStart_laneAgree
  tripleStart_laneAgree_pair
  tripleStart_mem
  tripleStart_memOf
  tripleStart_pc
  tripleStart_el
  tripleStart_gpr
  tripleStart_projRegs_inj
  tripleStartLo64
  tripleStartLo64_projRegs_inj
)
end

end CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DStart
