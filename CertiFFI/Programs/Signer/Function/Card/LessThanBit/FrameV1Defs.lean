/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.FrameRegisters
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RetF

open IsaWitness.Release.Export.SvebM1b (UserKeptV1)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

/-- The card's register frame at `PreservedV1` strength: `GprKept` and `UserKeptV1`. -/
def RegFrameV1 (A B : Regs) : Prop := GprKept A B ∧ UserKeptV1 A B

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
