/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Export.DeploymentFacts
public import IsaWitness.Chip.Export.EntryCore
public import IsaWitness.Chip.Export.EntryFeatures
public import IsaWitness.Chip.Export.EntryFeaturesOff
public import IsaWitness.Chip.Export.EntryMatch

public section
namespace CertiFFI.Card.Bridge.Chip.Entry
export _root_.IsaWitness.Chip.GB10 (entryCore matchedAtReset nonSecureAtReset entryFeatures entryFeaturesOff matchesChipFull_iff gb10Feat)
end CertiFFI.Card.Bridge.Chip.Entry
