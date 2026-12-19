/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.PathProof
/-! D2502 S2. Word plan and run composition. Instantiation needs fetch
and cycle evidence on the selected image. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.CTEnvelope
open CertiFFI.Card.Rules.Release.TwoRun.Dit.Shim

/-- The leaf case has no additional scratch and one secret result in X0. -/
def leaf (delta : BitVec 26) : List (BitVec 32) :=
  Plan.words ⟨delta, 0, [0], by decide⟩

export CertiFFI.Card.Rules.Release.TwoRun.Dit.Shim (Plan Path ShimCard AtWord erase_iff
  slots_iff pair_offset)
end CertiFFI.Card.Rules.Release.Export.CTEnvelope
