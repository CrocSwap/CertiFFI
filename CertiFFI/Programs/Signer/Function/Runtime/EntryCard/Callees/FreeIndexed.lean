/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.SiteB
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeTable
public import CertiFFI.Card.Walk.Control
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeFlags
public import CertiFFI.Card.Walk.MemoryDecode
public import CertiFFI.Card.Walk.Decode
public import CertiFFI.Card.Walk.Thread
public import CertiFFI.Card.Walk.Terminal
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeSetup

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL
namespace FreeSite
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {e : FreeObj.Ent} {k : LinuxK} {s : State}

theorem step15 (x : XF r P e k s) : (freeTable e).Block s 15 1 := by
  have rd := readAt x (n := 8) (b := e.l1Slot) (by simp [FreeObj.Ent.loads]) x.ok.l1R
  walk_mem x.valid, rd
  · change (e.gAt 15)[8] + IsaWitness.Std.Forms.AddSubExtend.regValue
      IsaWitness.ModelIface.Model.ExtendType.ExtendType_UXTX 0 (e.gAt 15)[9] = _
    rw [DecRefV2.uxtx_regValue0,x8At15,x9At15]
  · exact beq_iff_eq.mpr x.ok.l1Al
  · exact pcAdd (by decide) (by decide +kernel)
  · rfl
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step16 (x : XF r P e k s) : (freeTable e).Block s 16 1 := by
  have rd := readAt x (n := 8) (b := e.l2Slot) (by simp [FreeObj.Ent.loads]) x.ok.l2R
  walk_mem x.valid, rd
  · change (e.gAt 16)[8] + IsaWitness.Std.Forms.AddSubExtend.regValue
      IsaWitness.ModelIface.Model.ExtendType.ExtendType_UXTX 3 (e.gAt 16)[10] = _
    rw [DecRefV2.uxtx_regValue3,x8At16,x10At16]
  · exact beq_iff_eq.mpr x.ok.l2Al
  · exact pcAdd (by decide) (by decide +kernel)
  · rfl
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end FreeSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
