/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.WalkCensusDefs
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.SvebLdpAvoid
public import CertiFFI.Card.Rules.Release.Export.SvebRetAvoid

/-!
# `Release.TwoRun.WalkCensus`: a user cycle keeps the walk baseline registers (CT0 WalkBase census)

`walkLocs`: the walk-read registers outside the public set that the card's `WalkBase` pins
(`walk64`: stage 2, MPAM, MECID, EL3/POR, debug; `VTTBR_EL2`, `DBGPRCR`, `DBGOSDLR`,
the debug signals, `__apply_effective_shareability`) and the PSTATE fields `pinPS` keeps
(`pinFields`). Not here: `EDSCR`'s low bits and `walkGicSpe` (`GICC_CTLR`, the GIC active/pending
IDs, the SPE sample counters), which a memory read's OK path may write.
* `walkLocs_reach` / `walkLocs_end`: no cycle reach or end footprint overlaps `walkLocs`
  (`decide`).
* `walk_next`: from the card's cycle-start bundle (`S3Rebuild.Start`, as `next_agree`) and the
  word's split obligation `FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ walkLocs) w`
  (per word: `writesOkL`, the calls check and the call footprints avoiding `walkLocs`, as the
  card's `rebuildAvoid ++ btLocs` obligation), a user cycle keeps `walkLocs` from `s` to `t`.
* `walk_profile`, `walk_memRead`: RET's profile footprint and a load's memory-read footprint
  avoid `walkLocs`. The card words' declared writes (`writesOkL walkLocs w`) are the card's,
  alongside its `rebuildAvoid ++ btLocs` check (the same form-list filter).
-/

open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall userPcall_at_exec userPcall_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (retryScopePT runScopePT scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
open IsaWitness.Release.Export.CycleKeepsUser (agree_seeReset agree_comp)
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
set_option autoImplicit false

theorem walkLocs_reach :
    ∀ l ∈ walkLocs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp, x.overlaps l = false := by
  decide +kernel

theorem walkLocs_end : ∀ l ∈ walkLocs, ∀ x ∈ endFp, x.overlaps l = false := by
  decide +kernel

theorem walkLocs_see : ∀ l ∈ walkLocs, (Loc.bInt .SEE).overlaps l = false := by
  decide +kernel

/-- RET's profile footprint avoids `walkLocs`. -/
theorem walk_profile :
    ∀ y ∈ IsaWitness.Release.Export.ProfileCallOk.profileWs, ∀ l ∈ walkLocs,
      y.overlaps l = false := by
  decide +kernel

/-- A load's memory-read footprint avoids `walkLocs`. -/
theorem walk_memRead :
    ∀ y ∈ (IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15 : List Loc), ∀ l ∈ walkLocs,
      y.overlaps l = false := by
  decide +kernel

section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}

/-- **WalkBase census.** From the card's cycle-start bundle at `seeReset s` (`S3Rebuild.Start`)
and the word's split obligation over `rebuildAvoid ++ walkLocs`, a user cycle keeps `walkLocs`
from `s` to `t` (the cycle frame `cycle_agree_splitPL` at `walkLocs`, then the SEE reset). -/
theorem walk_next (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ walkLocs) w)
    (hcyc : UserCycle real inv s t) : Agree walkLocs s.regs t.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  exact agree_comp (agree_seeReset walkLocs_see s)
    (cycle_agree_splitPL walkLocs_reach walkLocs_end (fun _ hl => List.mem_append_right _ hl)
      (fun a b h => userPcall_det a b
        (agree_sub (fun l hl => List.mem_append_left _ (avoidLocs_sub l hl)) h))
      IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS (runScopePT B.H B.hRS)
      (retryScopePT B.H B.hRT) (userPcall_at_exec IsaWitness.Export.S4.s4_fetchInstr B.H B.hK B.hP)
      B.hfetch hav hcyc)

end

end CertiFFI.Card.Rules.Release.TwoRun
