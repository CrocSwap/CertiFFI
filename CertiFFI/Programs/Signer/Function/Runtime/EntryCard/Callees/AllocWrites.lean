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
private theorem low32 (v : BitVec 64) : BitVec.extractLsb 31 0 v = v.setWidth 32 := by
  change (v >>> (0 : Nat)).setWidth 32 = _
  rw [BitVec.ushiftRight_zero]

private theorem low16 (v : BitVec 64) : BitVec.extractLsb 15 0 v = v.setWidth 16 := by
  change (v >>> (0 : Nat)).setWidth 16 = _
  rw [BitVec.ushiftRight_zero]

theorem step14 (x : XA r P e k s) : (allocTable e).Block s 14 1 := by
  have wr := writeAt x (e.tls + 32#64) 8 (by simp [Alloc.Ent.stores])
  walk_mem x.valid, wr
  · change (e.gAt 14)[10] + 0#64 = _
    rw [x10At14,BitVec.add_zero]
  · change Mem.Store.isAligned (e.tls + 32#64) 8 = true
    apply beq_iff_eq.mpr
    have al := x.ok.tlsAl
    bv_omega
  · exact pcNext (by decide)
  · change (allocTable e).updated 14 (e.tls + 32#64) 8 (e.gAt 14)[11] = _
    rw [x11At14] <;> rfl

theorem step19 (x : XA r P e k s) : (allocTable e).Block s 19 1 := by
  have wr := writeAt x (e.blk) 8 (by simp [Alloc.Ent.stores])
  walk_mem x.valid, wr
  · change (e.gAt 19)[0] + 0#64 = _
    rw [x0At19,BitVec.add_zero]
  · exact beq_iff_eq.mpr (x.ok.blkAl)
  · exact pcNext (by decide)
  · rfl

theorem step20 (x : XA r P e k s) : (allocTable e).Block s 20 1 := by
  have wr := writeAt x (e.pg + 8#64) 8 (by simp [Alloc.Ent.stores])
  walk_mem x.valid, wr
  · change (e.gAt 20)[9] + 8#64 = _
    rw [x9At20]
  · change Mem.Store.isAligned (e.pg + 8#64) 8 = true
    apply beq_iff_eq.mpr
    have al := x.ok.pgAl
    bv_omega
  · exact pcNext (by decide)
  · change (allocTable e).updated 20 (e.pg + 8#64) 8 (e.gAt 20)[8] = _
    rw [x8At20] <;> rfl

theorem step22 (x : XA r P e k s) : (allocTable e).Block s 22 1 := by
  have wr := writeAt x (e.pg + 16#64) 4 (by simp [Alloc.Ent.stores])
  walk_mem x.valid, wr
  · change (e.gAt 22)[9] + 16#64 = _
    rw [x9At22]
  · change Mem.Store.isAligned (e.pg + 16#64) 4 = true
    apply beq_iff_eq.mpr
    have al := x.ok.pgAl
    bv_omega
  · exact pcNext (by decide)
  · change (allocTable e).updated 22 (e.pg + 16#64) 4 (BitVec.extractLsb 31 0 (e.gAt 22)[8]) = _
    rw [low32,x8At22,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq] <;> rfl

theorem step23 (x : XA r P e k s) : (allocTable e).Block s 23 1 := by
  have wr := writeAt x (e.blk + 4#64) 2 (by simp [Alloc.Ent.stores])
  walk_mem x.valid, wr
  · change (e.gAt 23)[0] + 4#64 = _
    rw [x0At23]
  · change Mem.Store.isAligned (e.blk + 4#64) 2 = true
    apply beq_iff_eq.mpr
    have al := x.ok.blkAl
    bv_omega
  · exact pcNext (by decide)
  · change (allocTable e).updated 23 (e.blk + 4#64) 2 (BitVec.extractLsb 15 0 (e.gAt 23)[19]) = _
    rw [low16,x19At23] <;> rfl

end AllocSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
