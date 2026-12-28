/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Waypoint.MemDefs
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Release.Export.Waypoint
set_option autoImplicit false

/-- The `n` addresses from `lo` (one footprint interval). -/
def span (lo n : Nat) : List Nat := (List.range n).map (lo + ·)

end CertiFFI.Card.Rules.Release.Export.Waypoint
