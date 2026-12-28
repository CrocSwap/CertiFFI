/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.FrameRegisters
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RetF

open IsaWitness.Release.Export.SvebM1b (UserKept)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

/-- The card's register frame: `GprKept` and `UserKept`. -/
def RegFrame (A B : Regs) : Prop := GprKept A B ∧ UserKept A B

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
