/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitMemDefsFacts
public import IsaWitness.Release.Export.KitMemDefs
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Arch.Interface.Translate.View

open IsaWitness.Release.Export.KitMem (InFoot TagEq WriteNoAlias)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- The tag closure of an address set (for INCLUSION-defined sets: footprints, own writes). -/
def TagClosed (F : BitVec 64 → Prop) (x : BitVec 64) : Prop := ∃ y, F y ∧ TagEq x y

/-- The tag interior of an address set (for EXCLUSION-defined sets: every tagged twin of `x`
is in `F`). -/
def TagInterior (F : BitVec 64 → Prop) (x : BitVec 64) : Prop := ∀ y, TagEq x y → F y

end CertiFFI.Card.Rules.Release.Export.KitMem
