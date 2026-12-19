/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessState
public import CertiFFI.Card.Bridge.ModelIface.Step.TwoRun.FetchPair

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
set_option autoImplicit false

/-- The state the fetch's walk sees at `stS`. -/
def stSF : State := { stS with regs := fetchInstrRegs stS.regs none }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0
