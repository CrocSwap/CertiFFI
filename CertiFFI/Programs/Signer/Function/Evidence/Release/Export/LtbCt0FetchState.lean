/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0State
public import CertiFFI.Card.Bridge.ModelIface.Step.TwoRun.FetchPair

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
set_option autoImplicit false

/-- The state the fetch's walk sees (`FetchReady.tables`). -/
noncomputable def stF (k : Bool) : State := { stK k with regs := fetchInstrRegs (stK k).regs none }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
