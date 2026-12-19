/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
open ArmFull
namespace CertiFFI.Card.Execution.Std.SveV1
set_option autoImplicit false

def RegisterControls (r q : Regs) : Prop :=
  q._PC = r._PC ∧ q.__BranchTaken = r.__BranchTaken ∧ q.__ThisInstrEnc = r.__ThisInstrEnc

end CertiFFI.Card.Execution.Std.SveV1
