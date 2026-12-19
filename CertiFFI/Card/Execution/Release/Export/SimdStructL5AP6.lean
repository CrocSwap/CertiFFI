/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.StructureEntrySummary

/-!
# [X] User Lane L5A PR6 (`M3`) Release exports (D1120)

Exports unified Release bundles (`FormData.Step` + `encode_inj` + `encode_mask` + `clearTop`)
for `Ld1LanePost`, `Ld2Lane`, `Ld3Lane`, and `Ld4Lane`.
-/

namespace CertiFFI.Card.Execution.Release.Export.SimdStructL5AP6
open IsaWitness.Release.Instruction.Lanes CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false

public section
export CertiFFI.Card.Execution.Memory.Lanes (
  ld1LanePost_release_bundle
  ld2Lane_release_bundle
  ld3Lane_release_bundle
  ld4Lane_release_bundle
)
end

end CertiFFI.Card.Execution.Release.Export.SimdStructL5AP6
