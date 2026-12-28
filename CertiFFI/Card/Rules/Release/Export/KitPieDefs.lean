/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitPieDefs
public import IsaWitness.ModelIface.Core.Interface.Vocab

open IsaWitness.Release.Export.KitPie (atB)
@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.KitPie

set_option autoImplicit false

/-- The image up to link address `hi` stays in the EL0 low half at base `b`. -/
def LowImage (b : BitVec 64) (hi : Nat) : Prop := b.toNat + hi ≤ 2 ^ 55

/-- The PCs at base `b` of a link-address region `R`. -/
def RegionB (b : BitVec 64) (R : BitVec 64 → Prop) (pc : BitVec 64) : Prop :=
  ∃ y, R y ∧ pc = atB b y

end CertiFFI.Card.Rules.Release.Export.KitPie
