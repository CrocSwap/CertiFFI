module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import IsaWitness.Release.Export.SvebLdpAvoid

/-! **`hav` at the LDP words** (indices 0, 1, 12, 15): `SvebM1b.formAvoidsOkPL_mem` with the userPcall memory adapters. Split from `Hav` (Doug D2451: every module under C-time 60 s). -/

@[expose] public section
namespace CertiFFI.Generic.Card.LessThanBit.Hav
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserOk IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.SvebM1b

theorem hav_0xa940ac28 [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts] :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs) 0xa940ac28#32 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_0xa940a809 [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts] :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs) 0xa940a809#32 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_0xa941b80d [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts] :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs) 0xa941b80d#32 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_0xa941a42c [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts] :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
      (rebuildAvoid ++ btLocs) 0xa941a42c#32 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CertiFFI.Generic.Card.LessThanBit.Hav
