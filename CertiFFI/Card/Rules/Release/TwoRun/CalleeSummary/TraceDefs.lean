/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std
set_option autoImplicit false
variable (step : State → State → Prop) (pcs : Nat → BitVec 64) (n : Nat)
  (Inv : Nat → State → Prop) (Fin : State → Prop)

/-- The body steps: from index `k + 1 < n`, every step lands at `pcs (k + 1)` with `Inv (k + 1)`. -/
def TraceBody : Prop :=
  ∀ k s t, k + 1 < n → s.regs._PC = pcs k → Inv k s → step s t →
    t.regs._PC = pcs (k + 1) ∧ Inv (k + 1) t

/-- The last step: from index `n - 1`, every step ends in `Fin`. -/
def TraceLast : Prop :=
  ∀ s t, s.regs._PC = pcs (n - 1) → Inv (n - 1) s → step s t → Fin t

/-- Progress: from every index some step exists. -/
def TraceProg : Prop :=
  ∀ k s, k < n → s.regs._PC = pcs k → Inv k s → ∃ t, step s t

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
