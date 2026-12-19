/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Arch.Interface.UserView

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView
set_option autoImplicit false

/-- The user-register projections agree, field by field (decidable). -/
def projEq (a b : State) : Bool :=
  decide ((projRegs a).pc = (projRegs b).pc) && decide ((projRegs a).sp = (projRegs b).sp) &&
  decide (a.regs.gpr = b.regs.gpr) &&
  decide (∀ i : Fin 32, (projRegs a).vlow i = (projRegs b).vlow i) &&
  decide ((projRegs a).fpControl = (projRegs b).fpControl) &&
  decide ((projRegs a).fpStatus = (projRegs b).fpStatus) &&
  decide ((projRegs a).tlsRW = (projRegs b).tlsRW) &&
  decide ((projRegs a).tlsRO = (projRegs b).tlsRO) &&
  decide ((projRegs a).n = (projRegs b).n) && decide ((projRegs a).z = (projRegs b).z) &&
  decide ((projRegs a).c = (projRegs b).c) && decide ((projRegs a).v = (projRegs b).v)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqCycle
