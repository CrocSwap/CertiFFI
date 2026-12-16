module
public import IsaWitness.Release.Export.SvebBtypeEnd

/-! Per-word rebuild + BTYPE-carry avoid obligations (part 5), decided at `fullInventory`
(`SvebM1b.formAvoidsOkPL_of_checkL`, `calls_of_btiL`). One part per module: each word is a
~6 s kernel decide. -/

@[expose] public section
namespace CertiFFI.Generic.Card.LessThanBit.Hav
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserOk IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.SvebM1b


theorem hav_0xcb08012d :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs) 0xcb08012d#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_0xcb0901ca :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs) 0xcb0901ca#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_0xcb0b0149 :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs) 0xcb0b0149#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_0xcb0c01aa :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs) 0xcb0c01aa#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_0xd37ffd00 :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs) 0xd37ffd00#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

end CertiFFI.Generic.Card.LessThanBit.Hav
