/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWrap
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocMemory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocSetup
public import CertiFFI.Card.Walk.Thread
public import CertiFFI.Card.Walk.Terminal

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL
namespace AllocSite
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {e : Alloc.Ent} {k : LinuxK} {s : State}
theorem step10 (x : XA r P e k s) : (allocTable e).Block s 10 1 := by
  have read : (allocTable e).ReadAt s 10 (e.tls + 32#64) 16 (pair16 e.cnt e.heap) :=
    readAt x (by simp [Alloc.Ent.loads]) (pair x.ok)
  walk_mem x.valid, read
  · change (e.gAt 10)[10] + 0#64 = _
    rw [x10At10,BitVec.add_zero]
  · exact pcNext (by decide)
  · rfl

theorem step13 (x : XA r P e k s) : (allocTable e).Block s 13 1 := by
  have read := readAt x (n := 8) (b := e.slot) (by simp [Alloc.Ent.loads]) x.ok.slotR
  walk_mem x.valid, read
  · change (e.gAt 13)[9] + 280#64 = e.slot
    rw [x9At13]
  · exact beq_iff_eq.mpr x.ok.slotAl
  · exact pcNext (by decide)
  · rfl

theorem step15 (x : XA r P e k s) : (allocTable e).Block s 15 1 := by
  have read := readAt x (n := 8) (b := e.pg + 8#64) (by simp [Alloc.Ent.loads]) x.ok.blkR
  walk_mem x.valid, read
  · change (e.gAt 15)[9] + 8#64 = _
    rw [x9At15]
  · change Mem.Store.isAligned (e.pg + 8#64) 8 = true
    apply beq_iff_eq.mpr
    have al := x.ok.pgAl
    bv_omega
  · exact pcNext (by decide)
  · rfl

theorem step17 (x : XA r P e k s) : (allocTable e).Block s 17 1 := by
  have read := readAt x (n := 8) (b := e.blk) (by simp [Alloc.Ent.loads]) x.ok.nxtR
  walk_mem x.valid, read
  · change (e.gAt 17)[0] + 0#64 = _
    rw [x0At17,BitVec.add_zero]
  · exact beq_iff_eq.mpr x.ok.blkAl
  · exact pcNext (by decide)
  · rfl

theorem step18 (x : XA r P e k s) : (allocTable e).Block s 18 1 := by
  have read := readAt x (n := 4) (b := e.pg + 16#64) (by simp [Alloc.Ent.loads]) x.ok.usedR
  walk_mem x.valid, read
  · change (e.gAt 18)[9] + 16#64 = _
    rw [x9At18]
  · change Mem.Store.isAligned (e.pg + 16#64) 4 = true
    apply beq_iff_eq.mpr
    have al := x.ok.pgAl
    bv_omega
  · exact pcNext (by decide)
  · rfl

end AllocSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
