/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.ExcCallOk
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
public import CertiFFI.Card.Rules.Release.Export.ProfileCallOk
/-!
# GCS calls at the M1a export's call-site scope (`scallPT`)

`callOk_gcsPop` / `callOk_gcsPush` (ExcCallOk) are stated at a call-site scope giving `PartTakenQ`.
The M1a export `cycleKeepsUserSplitPT` uses `scallPT := LandScopeQ357S ∧ CensusEncQV2`, which gives
`PartTakenQ` at the GCS calls (`hk_gcsPop`, `hk_gcsPush`: they are not memory writes, `.sys` or
`.defect`), so `callOkUnder_scallPT` transports the facts. A card's RET (gcsPop) and BL (gcsPush)
discharge their `FormAvoidsOkP` call conjunct with `gcsPopPT` / `gcsPushPT` (`ws = []`). RET's
profiling call uses `profilePT_user` (`ws = profileWs`, which avoids `avoidLocs`).
-/
public section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
open CertiFFI.Card.Rules.Release.Export.ProfileCallOk
namespace CertiFFI.Card.Rules.Release.Export.GcsCallsPT
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open CertiFFI.Card.Rules.Release.Export.ExcCallOk CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.ProfileCallOk
set_option autoImplicit false

/-- At a `gcsPop` call, the census scope `CensusEncQV2` gives `PartTakenQ`. -/
theorem hk_gcsPop : ∀ {α : Type} (c : Call α) (u : State), c.kind = .gcsPop →
    CensusEncQV2 u c → PartTakenQ u c := by
  intro α c u hk h
  cases c with
  | mem m => cases m <;> simp_all [Call.kind, Mem.Call.kind, CensusEncQV2, WithWriteV2, NoDefectQ]
  | exc e => cases e <;> simp_all [Call.kind, Exc.kind]
  | sys op => cases op <;> simp_all [Call.kind]
  | userSys op => cases op <;> simp_all [Call.kind]
  | _ => simp_all [Call.kind]

/-- At a `gcsPush` call, the census scope `CensusEncQV2` gives `PartTakenQ`. -/
theorem hk_gcsPush : ∀ {α : Type} (c : Call α) (u : State), c.kind = .gcsPush →
    CensusEncQV2 u c → PartTakenQ u c := by
  intro α c u hk h
  cases c with
  | mem m => cases m <;> simp_all [Call.kind, Mem.Call.kind, CensusEncQV2, WithWriteV2, NoDefectQ]
  | exc e => cases e <;> simp_all [Call.kind, Exc.kind]
  | sys op => cases op <;> simp_all [Call.kind]
  | userSys op => cases op <;> simp_all [Call.kind]
  | _ => simp_all [Call.kind]

/-- RET's `gcsPop` at the export's call-site scope. -/
theorem gcsPopPT (P : State → Prop) (hP : ∀ s, P s → ExcCtx s) :
    CallOkUnder @scallPT P .gcsPop [] :=
  callOkUnder_scallPT hk_gcsPop (callOk_gcsPop @PartTakenQ P hP (fun _ _ h => h))

/-- BL's `gcsPush` at the export's call-site scope. -/
theorem gcsPushPT (P : State → Prop) (hP : ∀ s, P s → ExcCtx s) :
    CallOkUnder @scallPT P .gcsPush [] :=
  callOkUnder_scallPT hk_gcsPush (callOk_gcsPush @PartTakenQ P hP (fun _ _ h => h))

/-- At the export's own `userPcall`. -/
theorem gcsPopPT_user : CallOkUnder @scallPT userPcall .gcsPop [] :=
  gcsPopPT userPcall fun _ h => excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

theorem gcsPushPT_user : CallOkUnder @scallPT userPcall .gcsPush [] :=
  gcsPushPT userPcall fun _ h => excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

/-- The profiling footprint avoids the export's program frame list. -/
theorem profileWs_avoids : ∀ y ∈ profileWs, ∀ l ∈ avoidLocs, y.overlaps l = false := by decide

/-- RET's (and every branch's) profiling call at the export's call-site scope and `userPcall`. -/
theorem profilePT_user : CallOkUnder @scallPT userPcall .profile profileWs :=
  callOk_profile @scallPT userPcall fun _ h => excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

end CertiFFI.Card.Rules.Release.Export.GcsCallsPT
