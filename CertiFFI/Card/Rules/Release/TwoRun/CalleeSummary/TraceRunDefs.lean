/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import IsaWitness.ModelIface.Arch.Export.QuietPoll

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open CertiFFI.Card.Rules.Release.Export.LineCert IsaWitness.ModelIface.Arch.Export.QuietPoll
set_option autoImplicit false
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

/-- The trace invariant: the caller's `M k`, `Ready k` at `seeReset s`, and `QuietPend`. -/
def TInv (M : Nat → State → Prop) (k : Nat) (s : State) : Prop :=
  M k s ∧ Ready I hI (real := real) inv words Site k (seeReset s) ∧ QuietPend s.regs

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
