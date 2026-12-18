/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.KitPie

set_option autoImplicit false

/-- The load base is 4 KiB-aligned (`ADRP` pages shift with it). -/
def Aligned (b : BitVec 64) : Prop := b.toNat % 4096 = 0

/-- The image up to link address `hi` stays in the EL0 low half at base `b`. -/
def LowImage (b : BitVec 64) (hi : Nat) : Prop := b.toNat + hi ≤ 2 ^ 55

/-- The run address of link address `a` at load base `b`. -/
abbrev atB (b a : BitVec 64) : BitVec 64 := b + a

/-- The PCs at base `b` of a link-address region `R`. -/
def RegionB (b : BitVec 64) (R : BitVec 64 → Prop) (pc : BitVec 64) : Prop :=
  ∃ y, R y ∧ pc = atB b y

end CertiFFI.Card.Rules.Release.Export.KitPie
