/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StructClaim

/-! The claim about a function that reads structs and has a loop. `ReadsBlocks` with the ending of `NumberLoop`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Like `ReadsBlocks`, for a function with a loop. The claim is that the call does end. It does not say after how many
instructions. -/
def BlocksLoop (bits : Nat) (f : Code) (blocks : List Block) (kept result : Nat)
    (value : State → Ins blocks → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <| ∀ xs, All s blocks xs →
    Stops plan E s (InAreas (areas s blocks xs)) fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = value s xs

end CertiFFI.Card.Entry.CallSafety.Claim
end
