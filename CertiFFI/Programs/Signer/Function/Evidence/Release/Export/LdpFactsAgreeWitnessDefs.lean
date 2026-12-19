/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0State
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgreeWitness
set_option autoImplicit false
open IsaWitness.ModelIface.Model IsaWitness.Std Sail ArmFull
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)

/-- `stK true` with `x0` flipped: a register outside `rebuildLocs` and the card word's registers
(`x1`, `x8`, `x11`). -/
noncomputable def rX : Regs :=
  IsaWitness.Std.Forms.AddSubShift.writeX64 0 ((stK true).regs.gpr[0] ^^^ 1#64) (stK true).regs

/-- `stK true` with `rX`. -/
noncomputable def tX : State := { stK true with regs := rX }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgreeWitness
