/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- `hi ++ lo` as 16 bytes (low half first in memory). -/
def pair16 (lo hi : BitVec 64) : BitVec (16 * 8) := (hi ++ lo).cast (by decide)

end CertiFFI.Card.Rules.Release.Export.SvebM1b
