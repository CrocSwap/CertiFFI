/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Regs
public import CertiFFI.Card.Bridge.ModelIface.Step.TwoRun.FetchPair

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
set_option autoImplicit false

/-- The registers the fetch's walk sees (both states). -/
noncomputable def regsF : Regs := fetchInstrRegs regsK none

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
