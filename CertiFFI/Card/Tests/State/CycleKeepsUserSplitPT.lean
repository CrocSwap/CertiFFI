/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
public import CertiFFI.Card.Tests.State.CycleKeepsUserSplitPLWitness

open IsaWitness.Release.Export.CycleKeepsUserSplitPT (formAvoidsOkPL_anti)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- **Non-vacuity of `cycleKeepsUserSplitPT`**, with no hypothesis (the W11 start). -/
theorem witnessPT (real : Type) [SailReal real] :
    CycleKeepsUserSplitPLWitness real IsaWitness.Release.Export.FormInventory.fullInventory
      @LandScopeQ357S @scallPT userP userPcall avoidLocs := by
  obtain ⟨inv, s, c, acc, w, sF, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.witness real
  exact ⟨inv, s, c, acc, w, sF, h1, h2, h3, h4, h5, h6,
    formAvoidsOkPL_anti (fun _ _ h => h.1) h7, h8, h9⟩

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
