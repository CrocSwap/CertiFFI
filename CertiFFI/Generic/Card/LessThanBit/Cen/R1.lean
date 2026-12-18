module
public import IsaWitness.Release.Export.SvebBtypeEnd
public import CertiFFI.Generic.Card.LessThanBit.CT0CenLocs

/-! Per-word rebuild + BTYPE-carry + CT0 walk-baseline (`CT0CenLocs.walkLocs`) avoid obligations
(part 1), decided at `fullInventory`
(`SvebM1b.formAvoidsOkPL_of_checkL`, `calls_of_btiL`). One part per module: each word is a
~6 s kernel decide. -/

@[expose] public section
namespace CertiFFI.Generic.Card.LessThanBit.Cen
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserOk IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.SvebM1b


theorem cen_0x8a0b014b :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) 0x8a0b014b#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem cen_0x8a0c01a9 :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) 0x8a0c01a9#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem cen_0x8a0d012b :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) 0x8a0d012b#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem cen_0x8a290108 :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) 0x8a290108#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem cen_0x8a2a0108 :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) 0x8a2a0108#32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

end CertiFFI.Generic.Card.LessThanBit.Cen
