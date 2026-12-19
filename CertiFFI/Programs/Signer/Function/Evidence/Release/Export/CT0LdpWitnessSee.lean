/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The witness `R`. -/
def RW (s : State) : Prop := Register.SEE.get s.regs = -1

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
