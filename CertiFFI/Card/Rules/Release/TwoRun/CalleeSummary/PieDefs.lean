/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitPieDefs
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs

open IsaWitness.Release.Export.KitPie (Aligned)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Pie
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open CertiFFI.Card.Rules.Release.Export.KitPie CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option autoImplicit false
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **The base-parametric callee contract** (D2440): `Holds (S b)` at every 4 KiB-aligned load
base `b` keeping the image (link addresses up to `hi`) in the EL0 low half. -/
def PieHolds (S : BitVec 64 → Summary) (hi : Nat) : Prop :=
  ∀ b, Aligned b → LowImage b hi → Holds I hI real inv (S b)

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Pie
