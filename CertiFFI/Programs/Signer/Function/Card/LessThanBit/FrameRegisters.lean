/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOffDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The card's write set: X0, X8-X14. -/
def WriteSet : List Nat := [0, 8, 9, 10, 11, 12, 13, 14]

/-- `B`'s general registers outside `WriteSet` are `A`'s. -/
def GprKept (A B : Regs) : Prop :=
  ∀ (i : Nat) (h : i < 31), i ∉ WriteSet → B.gpr[i] = A.gpr[i]

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
