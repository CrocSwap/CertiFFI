/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0Walk
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Regs
public import CertiFFI.Card.Bridge.Release.TwoRun.RetWordDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The witness `J`. -/
def JW (s : State) : Prop :=
  UserView.StepReady s ∧ WalkNonPubEq LtbCt0Witness.regsK s.regs ∧
  s.regs.PSTATE.BTYPE = 0#2 ∧ ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
