/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1

set_option autoImplicit false

/-- The low `k` bits set (for `k ≤ 64`). -/
def lowMask64 (k : Nat) : BitVec 64 := BitVec.allOnes 64 >>> (64 - k)

end CertiFFI.Card.Rules.Release.Export.KitL1
