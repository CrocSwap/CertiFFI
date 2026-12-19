/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2State
public import CertiFFI.Card.Bridge.Base.Interface.TwoRun

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The witness state. -/
abbrev stR : State := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2.stS

/-- The witness's EL0 ID view (the deployment's `F₀`). -/
def F0W : ArmFull.Feature → Bool := featureAt stR.regs

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.WitnessR
