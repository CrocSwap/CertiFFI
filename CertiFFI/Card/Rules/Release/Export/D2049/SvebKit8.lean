/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Tests.State.CardW11
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
/-!
# IsaWitness.Release.Export.D2049.SvebKit8: D2049 joint witnesses (Doug D2189), batch 8

The `S3Rebuild.Start` / `UserCycle` rows at the concrete readable start `W11.st` (word
`0x91000000`, `ADD X0, X0, #0`), generic in the real carrier under the `Laws` allowlist:
`start_of_entry_W11` (the start bundle), `CardW11.userCycle_w11` (the cycle),
`S3RebuildCfg.formAvoidsOkPL_rebuild_W11` (the rebuild obligation), and for the BTYPE rows the
word check over `rebuildAvoid ++ btLocs` (`formAvoidsOkPL_of_checkL`, decided by the kernel)
with `hti` from `hti_of_s3`.
-/
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CardW11
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Tests.State.W11
namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit8
open CertiFFI.Card.Tests.State
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option autoImplicit false
set_option linter.unusedVariables false
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Release
open CertiFFI.Card.Tests.State.W11 CertiFFI.Card.Rules.Release.Export.CodeFetchView
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.S3Rebuild (Start)
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := IsaWitness.Release.s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

theorem hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 = 0x91000000#32 := by decide

theorem av_rebuild : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid
    (codeWord 0x00#8 0x00#8 0x00#8 0x91#8) := by
  rw [hw]; exact CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.formAvoidsOkPL_rebuild_W11

theorem av_bt : FormAvoidsOkPL @scallPT userPcall fullInventory
    (rebuildAvoid ++ CertiFFI.Card.Rules.Release.Export.SvebM1b.btLocs)
    (codeWord 0x00#8 0x00#8 0x00#8 0x91#8) := by
  rw [hw]
  exact IsaWitness.Release.Export.SvebM1b.formAvoidsOkPL_of_checkL (by decide +kernel)
    (CertiFFI.Card.Rules.Release.Export.SvebM1b.calls_of_btiL (by decide +kernel))

theorem eret : (codeWord 0x00#8 0x00#8 0x00#8 0x91#8).extractLsb' 12 20 ≠
    CertiFFI.Card.Rules.Release.Export.SvebM1b.eretTop := by
  rw [hw]; decide

theorem w_cycle_taken : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32) (sF : State), Start real inv s c acc w sF ∧
      FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w ∧ UserCycle real inv s t := by
  intro real _ _
  obtain ⟨c, acc, sF, B⟩ := CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11.start_of_entry_W11 real
  obtain ⟨t, hc⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 real
  exact ⟨_, st, t, c, acc, _, sF, B, av_rebuild, hc⟩

theorem w_next_btype_s3 : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32) (sF : State), Start real inv s c acc w sF ∧
      FormAvoidsOkPL @scallPT userPcall inv
        (rebuildAvoid ++ CertiFFI.Card.Rules.Release.Export.SvebM1b.btLocs) w ∧
      w.extractLsb' 12 20 ≠ CertiFFI.Card.Rules.Release.Export.SvebM1b.eretTop ∧ UserCycle real inv s t := by
  intro real _ _
  obtain ⟨c, acc, sF, B⟩ := CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11.start_of_entry_W11 real
  obtain ⟨t, hc⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 real
  exact ⟨_, st, t, c, acc, _, sF, B, av_bt, eret, hc⟩

theorem w_next_btype : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32) (sF : State), Start real inv s c acc w sF ∧
      FormAvoidsOkPL @scallPT userPcall inv
        (rebuildAvoid ++ CertiFFI.Card.Rules.Release.Export.SvebM1b.btLocs) w ∧
      (∀ (sF sX : State) (drawn : ArmFull.__InstrEnc × BitVec 32),
        ReachExec (seeReset s) sF sX drawn w → ArmFull.Register.__ThisInstr.get sX.regs = w) ∧
      w.extractLsb' 12 20 ≠ CertiFFI.Card.Rules.Release.Export.SvebM1b.eretTop ∧ UserCycle real inv s t := by
  intro real _ _
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨c, acc, sF, B⟩ := CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11.start_of_entry_W11 real
  obtain ⟨t, hc⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 real
  exact ⟨_, st, t, c, acc, _, sF, B, av_bt,
    CertiFFI.Card.Rules.Release.Export.SvebM1b.hti_of_s3 IsaWitness.Export.S4.s4_fetchInstr B.H _, eret, hc⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit8
