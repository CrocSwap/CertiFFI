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
theorem step0 (x : XA r P e k s) : (allocTable e).Block s 0 1 := by
  have wr := writeAt x (e.fp) 16 (by simp [Alloc.Ent.stores])
  walk_mem x.valid, wr
  · change e.sp + (-32#64) = e.sp - 32#64
    rw [BitVec.sub_eq_add_neg]
  · exact stack x.ok _ _
  · exact beq_iff_eq.mpr (fpAligned x.ok)
  · exact pcNext (by decide)
  · rfl
  · rfl

theorem step1 (x : XA r P e k s) : (allocTable e).Block s 1 1 := by
  have wr := writeAt x (e.fp + 16#64) 8 (by simp [Alloc.Ent.stores])
  walk_mem x.valid, wr
  · rfl
  · exact stack x.ok _ _
  · change Mem.Store.isAligned (e.fp + 16#64) 8 = true
    apply beq_iff_eq.mpr
    have al := fpAligned x.ok
    bv_omega
  · exact pcNext (by decide)
  · change (allocTable e).updated 1 (e.fp + 16#64) 8 (e.gAt 1)[19] = _
    rw [x19At1] <;> rfl

theorem step24 (x : XA r P e k s) : (allocTable e).Block s 24 1 := by
  have read := readAt x (n := 8) (b := e.fp + 16#64) (by simp [Alloc.Ent.loads]) x.ok.x19R
  walk_mem x.valid, read
  · rfl
  · exact stack x.ok _ _
  · change Mem.Store.isAligned (e.fp + 16#64) 8 = true
    apply beq_iff_eq.mpr
    have al := fpAligned x.ok
    bv_omega
  · exact pcNext (by decide)
  · rfl

theorem step25 (x : XA r P e k s) : (allocTable e).Block s 25 1 := by
  have read : (allocTable e).ReadAt s 25 e.fp 16 (pair16 e.g0[29] e.g0[30]) :=
    readAt x (by simp [Alloc.Ent.loads]) x.ok.fpR
  walk_mem x.valid, read
  · rfl
  · exact stack x.ok _ _
  · exact pcNext (by decide)
  · rfl
  · change e.sp - 32#64 + 32#64 = e.sp
    exact BitVec.sub_add_cancel _ _

end AllocSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
