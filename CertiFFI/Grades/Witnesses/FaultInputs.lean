/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.Fault

@[expose] public noncomputable section
namespace CertiFFI.Grades.Witnesses
set_option autoImplicit false

/-- Fault step for `skipInsn`: leaves state unchanged (`t = s`). -/
def fstepSkip : FaultStepRel := fun _ s t => t = s

end CertiFFI.Grades.Witnesses
