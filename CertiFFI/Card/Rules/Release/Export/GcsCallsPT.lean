/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.GcsCallsPT
public import CertiFFI.Card.Rules.Release.Export.ExcCallOk
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.Release.Export.ProfileCallOk
/-!
# GCS calls at the M1a export's call-site scope (`scallPT`)

`callOk_gcsPop` / `callOk_gcsPush` (ExcCallOk) are stated at a call-site scope giving `PartTakenQ`.
The M1a export `cycleKeepsUserSplitPT` uses `scallPT := LandScopeQ357S ∧ CensusEncQV2`, which gives
`PartTakenQ` at the GCS calls (`hk_gcsPop`, `hk_gcsPush`: they are not memory writes, `.sys` or
`.defect`), so `callOkUnder_scallPT` transports the facts. A card's RET (gcsPop) and BL (gcsPush)
discharge their `FormAvoidsOkP` call conjunct with `gcsPopPT` / `gcsPushPT` (`ws = []`). RET's
profiling call uses `profilePT_user` (`ws = profileWs`, which avoids `avoidLocs`).
-/
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs)
open IsaWitness.Release.Export.ProfileCallOk (profileWs)
public section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
open IsaWitness.Release.Export.ProfileCallOk
namespace CertiFFI.Card.Rules.Release.Export.GcsCallsPT
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open CertiFFI.Card.Rules.Release.Export.ExcCallOk CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.ProfileCallOk
set_option autoImplicit false

/-- The profiling footprint avoids the export's program frame list. -/
theorem profileWs_avoids : ∀ y ∈ profileWs, ∀ l ∈ avoidLocs, y.overlaps l = false := by decide

end CertiFFI.Card.Rules.Release.Export.GcsCallsPT
