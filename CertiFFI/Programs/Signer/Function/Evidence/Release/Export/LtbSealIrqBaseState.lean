/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessState

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness
open ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS)
set_option autoImplicit false

/-- The entry state with an IRQ pending: `stS` with `__GIC_Pending = some CNTV`. -/
noncomputable def stQ : State :=
  { stS with regs := Register.__GIC_Pending.set (some .InterruptID_CNTV) stS.regs }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealIrqWitness
