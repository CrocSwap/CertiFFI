/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public noncomputable section
open IsaWitness.Std
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

def wideCallKinds : List CallKind := [.load64B, .store64B, .store64BRet]

end CertiFFI.Card.Execution.Proof.Faults
