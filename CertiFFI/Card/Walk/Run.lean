/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Table
public import OSWitness.Standard.V1SealPath

/-! A sequence of actual uninterrupted instructions, including the
last instruction at a call or return boundary. No fetch past that cut
is needed to obtain a run. -/
open IsaWitness.Release.Export.KitMem (OwnWritesView)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_trans)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open KitMem S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

/-- The OS remains fixed throughout an uninterrupted run. -/
def cycleEdge (main : Nat) (k : LinuxK) (st : RunStep)
    (src : OSWitness.Standard.V1ProcessFrame.Source) (l : LinuxK) : Prop :=
  src = .user ∧ st.n = main ∧ st.kind = .cycle ∧ st.env = false ∧ k = l ∧
    SailCycleV42 Rat st.pre st.post ∧ st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2

namespace Table
variable {a : Table} {s t u : State} {i j : Nat}

/-- Each step is confined and has its own low-address frame, even when
a later write would undo its changes. -/
def Within (a : Table) (s : State) (st : RunStep) : Prop :=
  st.pre.regs._PC ≠ a.ret ∧ a.region st.pre.regs._PC ∧
    OwnWritesView st.pre st.post (TagClosed a.writes) ∧
  ∃ i < a.len, a.At s i st.pre

structure Run (a : Table) (n : Nat) (s t : State) : Prop where
  path : ∀ (main : Nat) (k : LinuxK), ∃ xs ks os,
    PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = n ∧ ∀ st ∈ xs, a.Within s st
  walk : Walks (seeReset s) (seeReset t)
  agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs
  extra : ExtraKept s.regs t.regs
  vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128
  frame : OwnWritesView s t (TagClosed a.writes)

theorem concat {main : Nat} {k l q : LinuxK} {xs ys ks os ls ps}
    (p : PathOf (cycleEdge main) k s xs ks os l t)
    (r : PathOf (cycleEdge main) l t ys ls ps q u) :
    ∃ ms ns, PathOf (cycleEdge main) k s (xs ++ ys) ms ns q u := by
  induction p with
  | nil => exact ⟨_,_,r⟩
  | cons pre one _ ih =>
    obtain ⟨_,_,tail⟩ := ih r
    exact ⟨_,_,.cons pre one tail⟩

theorem Run.append (x : a.Run i s t) (y : a.Run j t u) : a.Run (i+j) s u := by
  refine ⟨?_,x.walk.trans y.walk,agree_comp x.agree y.agree,extraKept_trans x.extra y.extra,
    fun r => (y.vec r).trans (x.vec r),fun q lo out => (y.frame q lo out).trans (x.frame q lo out)⟩
  intro main k
  obtain ⟨xs,_,_,p,len,each⟩ := x.path main k
  obtain ⟨ys,_,_,r,size,all⟩ := y.path main k
  obtain ⟨ms,ns,join⟩ := concat p r
  refine ⟨xs ++ ys,ms,ns,join,by rw [List.length_append,len,size],
    ?_⟩
  intro st mem
  rcases List.mem_append.mp mem with h | h
  · exact each st h
  obtain ⟨miss,region,frame,n,hn,atRow⟩ := all st h
  exact ⟨miss,region,frame,n,hn,atRow.toRow,atRow.cur,x.walk.trans atRow.walk,
    agree_comp x.agree atRow.agree,extraKept_trans x.extra atRow.extra⟩

/-- Bind the write bound to the same actions and kernel indices as the run. -/
theorem Run.bounded (x : a.Run i s t) (main : Nat) (k : LinuxK) :
    ∃ xs ks os, PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = i ∧
      (∀ st ∈ xs, st.pre.regs._PC ≠ a.ret ∧ a.region st.pre.regs._PC) ∧
      ∀ left st right, xs = left ++ st :: right →
        ∀ q : BitVec 64, q.getLsbD 55 = false → userMem st.pre q ≠ userMem st.post q →
          TagClosed a.writes q := by
  obtain ⟨xs,ks,os,p,len,each⟩ := x.path main k
  refine ⟨xs,ks,os,p,len,fun st h => ⟨(each st h).1,(each st h).2.1⟩,?_⟩
  intro left st right split q lo diff
  have mem : st ∈ xs := by rw [split]; simp
  exact Classical.byContradiction fun out => diff ((each st mem).2.2.1 q lo out).symm

end Table
end CertiFFI.Card.Walk
end
