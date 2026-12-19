/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0State

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordWitness
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)

/-- The step-start state of the example. -/
noncomputable def st0 (k : Bool) : State :=
  { stK k with regs := Register.SEE.set (-1) (stK k).regs }

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetWordWitness
