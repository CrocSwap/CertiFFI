/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CTEnvelope
/-! D2502. The slot at the largest negative STP displacement is reachable
in the word plan with 496 scratch bytes and a saved pair. -/
public section
namespace CertiFFI.Card.Rules.Release.Export.D2049.CTEnvelope
open CertiFFI.Card.Rules.Release.TwoRun.Dit.Shim

theorem lastSlot : ∃ (p : Plan) (i : Nat), i ∈ p.slots :=
  ⟨⟨0, 31, [0], by decide⟩, 31, (slots_iff _).mpr (by decide)⟩

end CertiFFI.Card.Rules.Release.Export.D2049.CTEnvelope
