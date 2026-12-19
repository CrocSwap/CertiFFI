/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView ArmFull
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

/-- Phase 0 separates writes even from raw walks suppressed by early translation checks. -/
def WalksKept (s t : State) : Prop :=
  ∀ va c, cfgAt s va = some c →
    ∀ d ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1,
      ∀ i < 8, t.mem.get? (d + i) = s.mem.get? (d + i)

end CertiFFI.Card.Execution.Proof.Translation
