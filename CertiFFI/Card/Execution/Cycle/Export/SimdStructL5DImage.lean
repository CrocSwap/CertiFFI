/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Structure.LaneTripleImage

/-!
# [X] User Lane L5D PR1 (`M3` A40): `LaneTripleImage` exports (D1135)

Exports the concrete GB10 `LD3 {v0.d, v1.d, v2.d}[0], [x1]` image at `PC = 0`, `X1 = 0xff0`:
mapped fetch at `PC = 0`, mapped first two reads (`0xff0`, `0xff8`), and absent third read
(`0x1000`, L3 translation fault).
-/

namespace CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DImage
open IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Structure (
  tripleWord
  tripleWord_clearTop
  tripleWord_schedule
  tripleCfg
  leByte64
  leByte32
  tripleMem
  fetchAccess4
  tripleMem_nonMMIO_tables
  tripleMem_nonMMIO_page
  tripleTranslate_fetch_pc0
  tripleTranslate_fetch_pc0_residuals
  tripleTranslate_read_lane0
  tripleTranslate_read_lane1
  tripleTranslate_read_lane2_absent
  tripleTranslate_read_lane2_fault
  tripleMem_fetchWord_pc0
  tripleMem_lane0_zero
  tripleMem_lane1_zero
)
end

end CertiFFI.Card.Execution.Cycle.Export.SimdStructL5DImage
