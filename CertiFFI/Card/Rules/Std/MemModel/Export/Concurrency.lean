/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunMTX
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Seqlock
public import IsaWitness.Release.Export.MemModelAtomic
public import CertiFFI.Card.Rules.Std.MemModel.SeqlockReader
public import IsaWitness.Std.MemModel.Export.InstructionFacts.OrderConsistent
public section
/-!
# Memory-model export: concurrency at cat level (Lane CO)

* Stage C2 (`Atomic`): `rmw_no_intervening`, `rmw_reads_co_pred` (atomicity of `rmw` pairs,
  covering load/store-exclusive pairs and LSE atomics).
* Stage C3 consumer (`SeqlockReader`): `seqlock_read_snapshot`.
* Witness support (`OrderConsistent`): `consistent_of_order` (consistency from a global order).
-/
