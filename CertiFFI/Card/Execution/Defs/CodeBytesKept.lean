/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView ArmFull
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

/-- Equality of stored bytes at every successful fetch alternative's 4 instruction bytes. -/
def CodeBytesKept (s t : State) (c : Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4,
      t.mem.get? (pa + i) = s.mem.get? (pa + i)

end CertiFFI.Card.Execution.Proof.Translation
