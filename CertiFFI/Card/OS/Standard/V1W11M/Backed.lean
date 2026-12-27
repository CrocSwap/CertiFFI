/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.TreeBacked
public import CertiFFI.Card.OS.Standard.V1W11M.Layout

open OSWitness.Standard.V1W11M (backed stM)
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace CertiFFI.Card.OS.Standard.V1W11M
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem dataBacked : DataMemoryBacked stM := by
  refine dataMemoryBacked_of_chain stM tbM tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_ (by decide) ?_ ?_
  · exact total
  · exact fun va c h => .inr (layout va c h)
  · intro l hl; unfold tbM; omega
  · intro l hl i hi; apply backed; unfold tbM; omega
  · intro i hi; apply backed; omega
  · intro l hl; unfold tbM; omega
  · intro k; rfl

end CertiFFI.Card.OS.Standard.V1W11M
