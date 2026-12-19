/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessState

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
set_option autoImplicit false

/-- The shared registers: `stC`'s with `x1 = 0x40` (the second object's address). -/
noncomputable def regsK : Regs := { stC.regs with gpr := stC.regs.gpr.set 1 0x40#64 }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
