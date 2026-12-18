/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.Inventory

@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Release.Export.KitStp

open IsaWitness.Forms.Impl

set_option autoImplicit false

/-- The little-endian pair data: `Xt` in the low 8 bytes, `Xt2` in the high 8. -/
def stpLE (d1 d2 : BitVec 64) : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) :=
  Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.pairFull 64 false d1 d2)

end CertiFFI.Card.Rules.Release.Export.KitStp
