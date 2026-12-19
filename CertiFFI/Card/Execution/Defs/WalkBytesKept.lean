/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView ArmFull
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

/-- Equality of stored bytes at the old walk's descriptor addresses. -/
def WalkBytesKept (s t : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop :=
  ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
    ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i)

end CertiFFI.Card.Execution.Proof.Translation
