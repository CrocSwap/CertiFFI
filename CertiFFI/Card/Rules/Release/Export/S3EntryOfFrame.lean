/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildFromFrame
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
/-!
# `S3EntryOfFrame`: the entry premises at the next cycle start (D2504 S4)

`start_of_entry` goes from the User entry premises at `seeReset s` to an S3 `Start`. This module goes
the other way, across one in-scope user cycle: from a `Start` at `s` and the cycle `s → t` (its
word's rebuild obligation), the same premises hold at `seeReset t`: `ChipPremises`,
`OsMaintainedPremises`, `EntryRun`, `CfgScope`, `ModelEmulatorOff` and `userP`. These are the
fields `S3RebuildFromFrame.rebuild` assembles before it needs the next word; no next-word fact is
used here. Data-memory backing comes from `S3RebuildMem.next_dataBacked`.
-/
open IsaWitness.Release.Export.S3Rebuild (next_agree next_noReset)
open IsaWitness.Release.Export.S3RebuildCfg (cfgCarry_of_agree cfgCarry_of_hyp noAlignCheck_of_agree pstate_IL_of_agree pstate_SS_of_agree rebuildAvoid)
open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open CertiFFI.Card.Rules.Release.Export.S3RebuildMem
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
namespace CertiFFI.Card.Rules.Release.Export.S3EntryOfFrame
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Std.Release
set_option autoImplicit false

/-- **The entry premises at the next cycle start.** -/
theorem entry_of_frame {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) :
    ChipPremises (seeReset t) ∧ OsMaintainedPremises (seeReset t) ∧
      IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset t) ∧ CfgScope (seeReset t) ∧
      ModelEmulatorOff (seeReset t) ∧ userP (seeReset t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Export.S3Fetch.facts
  have hAg := next_agree B hav hcyc
  have hC := cfgCarry_of_agree hAg (cfgCarry_of_hyp B.H)
  have hM : Mem.Store.MemPremises (seeReset t) :=
    ⟨hC.lse2, hC.noMTE2, noAlignCheck_of_agree hAg B.H.ready.el0
      B.H.ready.noAArch32Above ⟨0, B.H.hdataBacked.cfg 0⟩ B.H.memCfg.noAlignCheck⟩
  have ss := (pstate_SS_of_agree hAg).symm.trans B.H.noStep
  have il := (pstate_IL_of_agree hAg).symm.trans B.H.hnoIllegal
  obtain ⟨hK, hP⟩ := next_kept B hav hcyc
  have hdb := S3RebuildMem.next_dataBacked B hav hcyc
  exact ⟨⟨hK.ready.aa64el0, hK.ready.noAArch32Above, hK.ready.implementationParameters,
      hK.ready.securityEncoding, hK.ready.census, hC.intCfg, hC.nonSecure, hC.gcsEnRes0,
      hC.ls64Dep, hC.noMteStoreOnly, hC.mte4PAuth2, ⟨hC.esm, hC.pien⟩⟩,
    ⟨hK.ready.cfg.software, hK.ready.cfg.debugOff, hK.ready.cfg.catchQuiet,
      hK.ready.cfg.cycleReady, hC.syncCfg, hM, hC.pmuUserOff, ss, hdb⟩,
    ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.seeClean, hK.ready.noTx, next_noReset B hcyc, il⟩,
    hK.scope, hK.emuOff, hP⟩

end CertiFFI.Card.Rules.Release.Export.S3EntryOfFrame
