module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import IsaWitness.Release.Export.SvebRetAvoid

/-! **`hav` at the return word** (index 34): `SvebM1b.formAvoidsOkPL_ret`. Split from `Hav` (Doug D2451: every module under C-time 60 s). -/

@[expose] public section
namespace CertiFFI.Generic.Card.LessThanBit.Hav
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserOk IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.SvebM1b

/-- **`hav` at the return word**, over `rebuildAvoid` (RET writes the BTYPE locations, so not
over `btLocs`). -/
theorem hav_ret : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    rebuildAvoid (words 34) :=
  formAvoidsOkPL_ret (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CertiFFI.Generic.Card.LessThanBit.Hav
