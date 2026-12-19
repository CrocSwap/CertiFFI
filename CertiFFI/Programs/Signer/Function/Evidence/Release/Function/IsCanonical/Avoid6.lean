/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebLdpAvoid
public import CertiFFI.Card.Rules.Release.Export.SvebRetAvoid
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.AvoidBl
/-!
# `Release.Function.IsCanonical.Avoid6`: segment B's avoid facts (I3b)

`hav_k` for words 31 to 35 (the `bl` by `DecRef.formAvoidsOkPL_bl`): closed `decide +kernel`
checks, split for the per-run budget.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem hav_31 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 31) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_32 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 32) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_33 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 33) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_34 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 34) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_35 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 35) :=
  CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.formAvoidsOkPL_bl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
