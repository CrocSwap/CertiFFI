/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelLinearizeCarrierFacts
public import IsaWitness.Release.Export.MemModelLinearizeCarrier
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.ExecIface
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecIface
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Run
open IsaWitness.Std.MemModel.Bridge (localIdxOf)
open IsaWitness.Std.MemModel.Bridge (RunStep RunTrace)
open IsaWitness.Std.MemModel.Bridge.RunStep (atomic cycle)
public section
/-!
# Option B (B3): Linearization carrier bijection, metadata agreement, and `rf` transport

Connects a Sail-format run `R : Bridge.RunTrace` to its generic multi-agent run
`R.toIface : Conformance.HwRunTrace` and builds the exact carrier bijection between the linearized
single-thread carrier `BEv (runBs R)` and the multi-agent carrier `Conformance.RunEv R.toIface`:

* `RunTrace.toIface`: maps `Bridge.RunTrace` to `Conformance.HwRunTrace`.
* `bytesOfLog_meta_indep`: `isWrite`, `addr`, and (on writes) `val` of `bytesOfLog` are
  independent of the memory, access counter, and instruction counter.
* `fromRunEv` / `toRunEv`: mutual inverses between `Conformance.RunEv R.toIface` and
  `BEv (runBs R)`.
* `runBaseEv_agree`: exact agreement of `isW`, `isR`, `isExplicit`, `isTag`, `loc`, `size`,
  and `val` (using `runObs R` on reads) between `runBaseEv R.toIface e` and
  `evOfT (memFn R.init) (runObs R) (fromRunEv R e)`.
* `linSrc`, `linSrc_validSrc`, `linSrc_rf`: transports the existential `rf` of any
  `RealizesRunV2` execution `ex` to a `Thread.ValidSrc` for `asTrace R`.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

/-! ## `bytesOfLog` metadata invariance -/

/-! ## Step offset / flatMap indexing helpers -/

/-! ## Carrier bijection `fromRunEv` / `toRunEv` -/

/-! ## Step-order and `runBs` element agreement -/

/-! ## Event metadata agreement between `runBaseEv R.toIface` and `evOfT` on `asTrace R` -/

private theorem localIdxOf_cast {s1 s2 : RunStep} (h : s1 = s2) (x : s1.toIface.evType) :
    (localIdxOf s1 x).val = (localIdxOf s2 (congrArg IsaWitness.Std.MemModel.Bridge.RunStep.toIface h ▸ x)).val := by
  cases h; rfl

/-! ## `RealizesRunV2` metadata & `rf` transport (`ValidSrc`) -/

end CertiFFI.Card.Rules.Std.MemModel.Bridge
