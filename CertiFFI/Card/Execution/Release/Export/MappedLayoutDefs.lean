/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.MappedState

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Card.Execution.Memory.Atomic.MappedLayout
set_option autoImplicit false

def tbM (l : Nat) : Nat := l * 4096

def byte : PhysMem := fun a => (lookup a).getD 0

end CertiFFI.Card.Execution.Memory.Atomic.MappedLayout
