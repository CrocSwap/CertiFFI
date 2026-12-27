/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Tests.State.CycleKeepsUserSplitPLWitness

open IsaWitness.Release.Export.S3Rebuild (Start)
public section
namespace CertiFFI.Card.Rules.Release.Export.S3Rebuild
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Release
/-- **Non-vacuity of `Start`**: it holds at the W11 start state (M1a's witness). The W11 word meets
the rebuild obligation too (`formAvoidsOkPL_rebuild_W11`). -/
theorem start_witness (real : Type) [SailReal real] :
    ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32) (sF : State), Start real inv s c acc w sF := by
  obtain ⟨inv, s, c, acc, w, sF, h1, h2, h3, h4, h5, h6, -, h8, h9⟩ :=
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.witness real
  exact ⟨inv, s, c, acc, w, sF, h1, h2, h3, h4, h5, h6, h8, h9⟩

end CertiFFI.Card.Rules.Release.Export.S3Rebuild
