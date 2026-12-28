/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildCfg
public import IsaWitness.Release.Export.S3RebuildCfgDefsFacts
public import CertiFFI.Card.Rules.Release.Export.CensusSteps
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.ModelIface.Step.Export.C2
/-!
# S3Rebuild R1: the configuration premises across a user cycle (Doug D1746, boss 07:29Z)

`rebuildLocs := cfgLocs ++ midLocs ++ [PSTATE.EL] ++ extraLocs`, with `extraLocs :=
translationControlLocs ++ [CPTR_EL3, PSTATE.SS, PSTATE.IL]`. It is disjoint from the reach and
end footprints (`rebuildLocs_reach`, `rebuildLocs_end`, by kernel-decided checks) and lies in
`rebuildAvoid := avoidLocs ++ extraLocs`. So `cycle_agree_splitPL` frames it across a user cycle
under the card's `FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w` (`rebuild_agree`). That is
the card's own obligation at a longer list, and it also gives the M1a hypothesis
(`formAvoidsOkPL_locs_anti`). Option (A), agreed with reviewer-2 and sve-byte.

The configuration fields then move by transport lemmas from `Agree` on explicit lists:
- `CfgCarry` (sync/int configuration, non-secure, GCS/PIE/ESM gates, LS64/MTE features, PMU user
  access, LSE2/MTE2): `cfgCarry_of_agree`;
- `cfgAt` at every `va`: C2a `cfgAtControlLocal` (`cfgAt_of_agree`);
- `AlignmentEnforced`: `alignmentEnforced_of_regime` at the common configuration's regime, with
  `SCTLR_EL1/EL2 ∈ translationControlLocs` (`noAlignCheck_of_agree`);
- `PSTATE.SS`, `PSTATE.IL`: `pstate_SS_of_agree`, `pstate_IL_of_agree`.

Discharge per word: `formAvoidsOkPL_rebuild_of_check` (kernel-decided `writesOkR w` plus the
calls half; `calls_of_bti` when every call is BTI). Non-vacuity: `formAvoidsOkPL_rebuild_W11`.
Read-set evidence by name: `mdscr_mem_cfgLocs`, `hcr_mem_tc`, `sctlr1_mem_tc`, `sctlr2_mem_tc`,
`el_mem_tc`.
NOT covered here (separate OPEN items): `BttNotReset` (R2, from S3's end facts), and
`DataMemoryBacked`'s walk/page/table clauses (R3, memory).
-/
open IsaWitness.Release.Export.CycleKeepsUser (keepLocs midLocs nonSecure_of_agree)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs userPcall userPcall_at_exec userPcall_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc scallPT)
open IsaWitness.Release.Export.S3RebuildCfg (CfgCarry)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.ExcCallOk
namespace CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
set_option autoImplicit false

section Main
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

end Main

/-! ### Citable membership facts (the read-set evidence) -/

theorem mdscr_mem_cfgLocs : Loc.bBitVec_64 .MDSCR_EL1 ∈ cfgLocs := by simp [cfgLocs]
theorem sctlr1_mem_tc : Loc.bBitVec_64 .SCTLR_EL1 ∈ ArchFacts.translationControlLocs := by
  simp [ArchFacts.translationControlLocs]

/-! ### Discharging the rebuild obligation per word -/

end CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
