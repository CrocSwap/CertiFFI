/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model OSWitness.Machine OSWitness.Contract OSWitness.Standard
set_option autoImplicit false

/-- The card has returned: an EL0 state at the return address. -/
def CardReturned (ret : BitVec 64) (s : State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ s.regs._PC = ret

/-- Index `i` is in the card window opened at `i0`: no return at any view state in `[i0, i)`. -/
def InWindow (x : RealRun) (main : Nat) (ys : List State) (i0 : Nat) (ret : BitVec 64) (i : Nat) :
    Prop :=
  i0 ≤ i ∧ ∀ j sj, i0 ≤ j → j < i → prevState x main ys j = some sj → ¬ CardReturned ret sj

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
