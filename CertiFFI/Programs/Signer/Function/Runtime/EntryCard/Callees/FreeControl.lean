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

theorem step3 (x : XF r P e k s) : (freeTable e).Block s 3 1 := by
  walk_branch x.valid
  · exact lowDest x.ok (by decide) (by decide +kernel)
  · intro u h
    have f : FreeObj.Conds 3 u := h.test
    erw [f.le3 rfl]
    simp only [↓reduceIte, Table.destination]
    exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step5 (x : XF r P e k s) : (freeTable e).Block s 5 1 := by
  walk_branch x.valid
  · exact lowDest x.ok (by decide) (by decide +kernel)
  · intro u h
    have f : FreeObj.Conds 5 u := h.test
    erw [f.eq5 rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step7 (x : XF r P e k s) : (freeTable e).Block s 7 1 := by
  walk_branch x.valid
  · exact lowDest x.ok (by decide) (by decide +kernel)
  · intro u h
    have f : FreeObj.Conds 7 u := h.test
    erw [f.ne7 rfl]
    simp only [↓reduceIte, Table.destination]
    exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step8 (x : XF r P e k s) : (freeTable e).Block s 8 1 := by
  walk_branch x.valid
  · exact lowDest x.ok (by decide) (by decide +kernel)
  · unfold Table.destination
    exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step17 (x : XF r P e k s) : (freeTable e).Block s 17 1 := by
  walk_branch x.valid
  · exact lowDest x.ok (by decide) (by decide +kernel)
  · intro u h
    have nz : u.regs.gpr[0] ≠ 0#64 := by
      rw [h.gpr]
      change (e.gAt 17)[0] ≠ _
      rw [x0At17]
      exact x.ok.pgNz
    rw [ite_eq_right (by
      change ¬ ArmFull.Functions.IsZero u.regs.gpr[0] = true
      simpa [ArmFull.Functions.IsZero] using nz)]
    exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step21 (x : XF r P e k s) : (freeTable e).Block s 21 1 := by
  walk_branch x.valid
  · exact lowDest x.ok (by decide) (by decide +kernel)
  · intro u h
    have f : FreeObj.Conds 21 u := h.test
    erw [f.ne21 rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step28 (x : XF r P e k s) : (freeTable e).Block s 28 1 := by
  walk_branch x.valid
  · exact lowDest x.ok (by decide) (by decide +kernel)
  · intro u h
    have f : FreeObj.Conds 28 u := h.test
    erw [f.eq28 rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact pcAdd (by decide) (by decide +kernel)
  · exact gpSame (fun _ => rfl)
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step19 (x : XF r P e k s) : (freeTable e).Block s 19 1 := by
  walk_tls x.valid
  · exact x.entry.fgt
  · exact pcAdd (by decide) (by decide +kernel)
  · have tls : ArmFull.Register.TPIDR_EL0.get s.regs = e.tls := x.entry.tls
    rw [tls]
    rfl
  · intro t
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end FreeSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
