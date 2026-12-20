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

private theorem effect {i n : Nat} {b : VA} {d : BitVec (n*8)}
    (h : ∀ V, patch V b n (fun j => d.extractLsb' (8*j) 8) = e.stepV i V) :
    (freeTable e).updated i b n d = (freeTable e).view (i+1) :=
  h (e.viewAt i)

private theorem low32 (v : BitVec 64) : BitVec.extractLsb 31 0 v = v.setWidth 32 := by
  change (v >>> (0 : Nat)).setWidth 32 = _
  rw [BitVec.ushiftRight_zero]

theorem step24 (x : XF r P e k s) : (freeTable e).Block s 24 1 := by
  have wr := writeAt x (e.pg + 24#64) 8 (by simp [FreeObj.Ent.stores])
  walk_mem x.valid, wr with_gpr
  · change (e.gAt 24)[0] + 24#64 = _
    rw [x0At24]
  · change Mem.Store.isAligned (e.pg + 24#64) 8 = true
    apply beq_iff_eq.mpr
    have al := x.ok.pgAl
    bv_omega
  · exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · change (freeTable e).updated 24 (e.pg + 24#64) 8 (e.gAt 24)[1] = _
    erw [x1At24]
    exact effect (fun _ => rfl)
  · intro u t h kept
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step25 (x : XF r P e k s) : (freeTable e).Block s 25 1 := by
  have wr := writeAt x (e.a) 8 (by simp [FreeObj.Ent.stores])
  walk_mem x.valid, wr with_gpr
  · change (e.gAt 25)[1] + 0#64 = _
    rw [x1At25,BitVec.add_zero]
  · change Mem.Store.isAligned (e.a) 8 = true
    apply beq_iff_eq.mpr
    have al := x.ok.aAl
    bv_omega
  · exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · change (freeTable e).updated 25 (e.a) 8 (e.gAt 25)[8] = _
    erw [x8At25]
    exact effect (fun _ => rfl)
  · intro u t h kept
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step27 (x : XF r P e k s) : (freeTable e).Block s 27 1 := by
  have wr := writeAt x (e.pg + 16#64) 4 (by simp [FreeObj.Ent.stores])
  walk_mem x.valid, wr with_gpr
  · change (e.gAt 27)[0] + 16#64 = _
    rw [x0At27]
  · change Mem.Store.isAligned (e.pg + 16#64) 4 = true
    apply beq_iff_eq.mpr
    have al := x.ok.pgAl
    bv_omega
  · exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · change (freeTable e).updated 27 (e.pg + 16#64) 4 (BitVec.extractLsb 31 0 (e.gAt 27)[8]) = _
    erw [low32,x8At27,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    exact effect (fun _ => rfl)
  · intro u t h kept
    exact keepEq h.test kept

end FreeSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
