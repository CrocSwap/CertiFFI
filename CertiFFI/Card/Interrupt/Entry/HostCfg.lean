/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace CertiFFI.Card.Interrupt.Entry
set_option autoImplicit false

/-- The host configuration at a body state (burn-3/reviewer-2 shape (b): in J, not a ∀ over
model states): the EL0 regime is EL2&0 and `HCR_EL2.TGE = 1` (D-VHE), and physical IRQs are not
routed to EL3 (`SCR_EL3.IRQ = 0`; the firmware NS-IRQ-routing item). -/
def HostCfg (s : State) : Prop :=
  Translate.runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s =
      some .Regime_EL20 ∧
    ArmFull.Functions._get_HCR_EL2_Type_TGE (ArmFull.Register.HCR_EL2.get s.regs) = 1#1 ∧
    ArmFull.Functions._get_SCR_EL3_Type_IRQ (ArmFull.Register.SCR_EL3.get s.regs) = 0#1

end CertiFFI.Card.Interrupt.Entry
end
