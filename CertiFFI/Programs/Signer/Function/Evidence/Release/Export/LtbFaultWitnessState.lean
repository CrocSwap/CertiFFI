/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessState

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness
open ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
set_option autoImplicit false

/-- The faulting cycle start: `stC` with `PC = 0x1000` (VA page 1: invalid level-3 entry). -/
noncomputable def stF : State :=
  { stC with regs := { stC.regs with _PC := 0x1000#64 } }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbFaultWitness
