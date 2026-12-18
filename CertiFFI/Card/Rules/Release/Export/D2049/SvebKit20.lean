/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.CardW11
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
/-!
# `Release.Export.D2049.SvebKit20`: D2049 witnesses for `CardCycle` user-cycle rows (D2189 P1)

`CardCycle.noExc_of_el0`, `userCycle_of_el0` and `el0_iff_userCycle` are witnessed by a real
user cycle: the W11 cycle (`CardW11.userCycle_w11`, `ADD X0, X0, #0` at `W11.st`) run by the
model `__TopLevel` from `seeReset W11.st` on exact rationals (the witness-only carrier
`D2049.RatCarrier.ratReal` with its `SailReal.Laws` proof `ratLaws`, which the cycle needs) with
the full form inventory. The cycle ends at EL0,
so its run, its outcome and its EL0 end state meet each joint type.
-/
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CardW11
open CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
open CertiFFI.Card.Tests.State.W11
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit20
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model

attribute [local instance] CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratReal

/-- The W11 user cycle on `Rat`: its end state, run, outcome and EL0. -/
private theorem w11 : ∃ t : State,
    (__TopLevel (real := Rat) () : SailM Unit)
      (seeReset CertiFFI.Card.Tests.State.W11.st) = .ok () t ∧
    CycleOutcome Rat IsaWitness.Release.Export.FormInventory.fullInventory
      (seeReset CertiFFI.Card.Tests.State.W11.st) t ∧ t.regs.PSTATE.EL = 0#2 := by
  haveI := CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨t, hrun, hout, -, h0⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 Rat
  exact ⟨t, hrun, hout, h0⟩

/-- D2049 joint witness of `CardCycle.noExc_of_el0`: a cycle end state at EL0. -/
theorem w_noExc_of_el0 : ∃ (real : Type) (_ : SailReal real) (_ : InventoryWitnesses)
    (_ : State) (t : State), t.regs.PSTATE.EL = 0#2 := by
  obtain ⟨t, -, -, h0⟩ := w11
  exact ⟨Rat, inferInstance, IsaWitness.Release.Export.FormInventory.fullInventory,
    CertiFFI.Card.Tests.State.W11.st, t, h0⟩

/-- D2049 joint witness of `CardCycle.userCycle_of_el0`: the W11 run, outcome and EL0. -/
theorem w_userCycle_of_el0 : ∃ (real : Type) (_ : SailReal real) (inv : InventoryWitnesses)
    (s t : State),
    (__TopLevel (real := real) () : SailM Unit) (seeReset s) = .ok () t ∧
    CycleOutcome real inv (seeReset s) t ∧ t.regs.PSTATE.EL = 0#2 := by
  obtain ⟨t, hrun, hout, h0⟩ := w11
  exact ⟨Rat, inferInstance, _, _, t, hrun, hout, h0⟩

/-- D2049 joint witness of `CardCycle.el0_iff_userCycle`: the W11 run and outcome. -/
theorem w_el0_iff_userCycle : ∃ (real : Type) (_ : SailReal real) (inv : InventoryWitnesses)
    (s t : State),
    (__TopLevel (real := real) () : SailM Unit) (seeReset s) = .ok () t ∧
    CycleOutcome real inv (seeReset s) t := by
  obtain ⟨t, hrun, hout, -⟩ := w11
  exact ⟨Rat, inferInstance, _, _, t, hrun, hout⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit20
