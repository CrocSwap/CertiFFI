/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.Translation.WordDescFrame

open IsaWitness.Release.Export.Proof.Translation (async_desc_writes wordPremises_of_flat_frame)
public section
namespace CertiFFI.Card.Execution.Cycle.Export.WordDescFrame
export IsaWitness.Release.Export.Proof.Translation (wordPremises_of_flat_frame async_desc_writes)
end CertiFFI.Card.Execution.Cycle.Export.WordDescFrame
end
