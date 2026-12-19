/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessState

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness
open ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
set_option autoImplicit false

/-- The entry state with an IRQ pending: `stC` with `__GIC_Pending = some CNTV`. -/
noncomputable def stP : State :=
  { stC with regs := Register.__GIC_Pending.set (some .InterruptID_CNTV) stC.regs }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbIrqWitness
