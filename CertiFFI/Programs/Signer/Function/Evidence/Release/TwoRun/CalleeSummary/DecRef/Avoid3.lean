/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Code
public import CertiFFI.Card.Rules.Release.Export.SvebLdpAvoid
public import CertiFFI.Card.Rules.Release.Export.SvebRetAvoid
/-! Trace steps 18-23: each word avoids the rebuild locations and `btLocs` (D2309 C3). -/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem hav_18 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 18)) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_19 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 19)) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_20 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 20)) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_21 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 21)) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_22 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 22)) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_23 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 23)) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
