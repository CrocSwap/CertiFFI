/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.EntryScope
public import IsaWitness.Release.Export.EntryUser
public import IsaWitness.Release.Export.TwoRunEntryFetch

public section
namespace CertiFFI.Card.Bridge.Release.EntryReady
export _root_.IsaWitness.Release (entryScope)
export _root_.IsaWitness.Release.Export.EntryUser (initialized)
export _root_.IsaWitness.Release.Export.TwoRunEntryFetch (atEntry outputWidth)
end CertiFFI.Card.Bridge.Release.EntryReady
