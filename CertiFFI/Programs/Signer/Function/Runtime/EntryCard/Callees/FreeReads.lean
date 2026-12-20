/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem step0 (x : XF r P e k s) : (freeTable e).Block s 0 1 := by
  have rd := readAt x (n := 4) (b := e.a + 4#64) (by simp [FreeObj.Ent.loads]) x.ok.hiR
  walk_mem x.valid, rd
  · change (e.gAt 0)[0] + 4#64 = _
    rw [x0At0]
  · change Mem.Store.isAligned (e.a + 4#64) 4 = true
    apply beq_iff_eq.mpr
    have al := x.ok.aAl
    bv_omega
  · exact pcAdd (by decide) (by decide +kernel)
  · rfl
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step12 (x : XF r P e k s) : (freeTable e).Block s 12 1 := by
  have rd := readAt x (n := 8) (b := e.b + FreeObj.mapSlot) (by simp [FreeObj.Ent.loads]) x.ok.mapR
  walk_mem x.valid, rd
  · change (e.gAt 12)[8] + (FreeObj.mapSlot - pageOf FreeObj.mapSlot) = _
    rw [x8At12]
    rw [BitVec.add_assoc]
    rfl
  · change Mem.Store.isAligned (e.b + FreeObj.mapSlot) 8 = true
    apply beq_iff_eq.mpr
    have al := x.ok.bAl
    bv_omega
  · exact pcAdd (by decide) (by decide +kernel)
  · rfl
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step18 (x : XF r P e k s) : (freeTable e).Block s 18 1 := by
  have rd := readAt x (n := 8) (b := e.pg) (by simp [FreeObj.Ent.loads]) x.ok.ownR
  walk_mem x.valid, rd
  · change (e.gAt 18)[0] + 0#64 = _
    rw [x0At18]
    rw [BitVec.add_zero]
  · change Mem.Store.isAligned (e.pg) 8 = true
    apply beq_iff_eq.mpr
    have al := x.ok.pgAl
    bv_omega
  · exact pcAdd (by decide) (by decide +kernel)
  · rfl
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step22 (x : XF r P e k s) : (freeTable e).Block s 22 1 := by
  have rd := readAt x (n := 8) (b := e.pg + 24#64) (by simp [FreeObj.Ent.loads]) x.ok.headR
  walk_mem x.valid, rd
  · change (e.gAt 22)[0] + 24#64 = _
    rw [x0At22]
  · change Mem.Store.isAligned (e.pg + 24#64) 8 = true
    apply beq_iff_eq.mpr
    have al := x.ok.pgAl
    bv_omega
  · exact pcAdd (by decide) (by decide +kernel)
  · rfl
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step23 (x : XF r P e k s) : (freeTable e).Block s 23 1 := by
  have rd := readAt x (n := 4) (b := e.pg + 16#64) (by simp [FreeObj.Ent.loads]) x.ok.usedR
  walk_mem x.valid, rd
  · change (e.gAt 23)[0] + 16#64 = _
    rw [x0At23]
  · change Mem.Store.isAligned (e.pg + 16#64) 4 = true
    apply beq_iff_eq.mpr
    have al := x.ok.pgAl
    bv_omega
  · exact pcAdd (by decide) (by decide +kernel)
  · rfl
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end FreeSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
