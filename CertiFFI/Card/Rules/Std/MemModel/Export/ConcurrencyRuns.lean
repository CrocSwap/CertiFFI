/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.SeqlockRun
public import IsaWitness.Std.MemModel.Export.InstructionData.CatEmbed
public import IsaWitness.Release.Export.MemModelRunMTBarRestrict
public section
/-!
# Memory-model export: concurrency on runs with barrier events (Lane CO)

* `SeqlockRun`: the reader ordering derived from `DMB LD` cycles on runs (`seqlock_run_pass`).
* `CatEmbed`: `consistent_pull` (cat consistency transfers along an embedding that adds only
  non-memory events).
* `RunMTBarRestrict`: `restrict` (the barrier form of the realisation restricts to the
  memory-only form).
-/
