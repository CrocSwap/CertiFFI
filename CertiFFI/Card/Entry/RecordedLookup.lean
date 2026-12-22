/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Retired
public import CertiFFI.Card.Walk.TimedPath

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Release.Export
open KitMem S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {n i main : Nat}
  {a z s t : State} {k l : LinuxK} {xs ks os}

/-- Locate the exact occurrence on the supplied path, even when a PC repeats. -/
theorem locate (path : PathOf (cycleEdge main) k a xs ks os l z) (lt : i < xs.length)
    (pre : RunG (UserCycle Rat fullInventory) i a s) :
    ∃ ys ls ps p rest, xs = ys ++ p :: rest ∧ ys.length = i ∧
      PathOf (cycleEdge main) k a ys ls ps k s ∧ p.pre = s ∧ cycleEdge main k p .user k := by
  induction path generalizing i with
  | nil => simp at lt
  | @cons k k' kf u v p o rest ks os hp edge _ ih =>
    subst u
    obtain ⟨rfl,_,_,_,rfl,_⟩ := show cycleEdge _ _ _ _ _ from edge
    cases pre with
    | zero => exact ⟨[],_,_,p,rest,rfl,rfl,.nil _ _,rfl,edge⟩
    | succ e tail =>
      have h := edge.2.2.2.2.2.1.symm.trans e.1
      injection h with eq
      subst_vars
      obtain ⟨ys,ls,ps,q,after,split,len,front,pos,step⟩ := ih (by simp at lt; omega) tail
      exact ⟨p::ys,_,_,q,after,by rw [split]; rfl,by simp [len],.cons rfl edge front,pos,step⟩

theorem lookupWithWalk (log : Recorded plan E P n a z) (main : Nat) (k : LinuxK) (lt : i < n)
    (pre : RunG (UserCycle Rat fullInventory) i a s) :
    ∃ ys ls ps p rest ks os op align,
      PathOf (cycleEdge main) k a (ys ++ p :: rest) ks os k z ∧
      (ys ++ p :: rest).length = n ∧ ys.length = i ∧
      PathOf (cycleEdge main) k a ys ls ps k s ∧ p.pre = s ∧
      cycleEdge main k p .user k ∧ Within E p ∧ Walks (seeReset a) (seeReset p.pre) ∧
      plan s.regs._PC = some (op,align) ∧ Retired E P p op align := by
  obtain ⟨xs,ks,os,path,len,each⟩ := log.visits main k
  obtain ⟨ys,ls,ps,p,rest,split,size,front,pos,edge⟩ := locate path (by omega) pre
  subst xs
  obtain ⟨within,walk,op,align,pc,r⟩ := each p (by simp)
  exact ⟨ys,ls,ps,p,rest,ks,os,op,align,path,len,size,front,pos,edge,within,walk,by rwa [← pos],r⟩

theorem lookup (log : Recorded plan E P n a z) (main : Nat) (k : LinuxK) (lt : i < n)
    (pre : RunG (UserCycle Rat fullInventory) i a s) :
    ∃ ys ls ps p rest ks os op align,
      PathOf (cycleEdge main) k a (ys ++ p :: rest) ks os k z ∧
      (ys ++ p :: rest).length = n ∧ ys.length = i ∧
      PathOf (cycleEdge main) k a ys ls ps k s ∧ p.pre = s ∧
      cycleEdge main k p .user k ∧ Within E p ∧
      plan s.regs._PC = some (op,align) ∧ Retired E P p op align := by
  obtain ⟨ys,ls,ps,p,rest,ks,os,op,align,path,len,size,front,pos,edge,within,_,pc,r⟩ :=
    log.lookupWithWalk main k lt pre
  exact ⟨ys,ls,ps,p,rest,ks,os,op,align,path,len,size,front,pos,edge,within,pc,r⟩

theorem lookupCycle (log : Recorded plan E P n a z) (k : LinuxK) (lt : i < n)
    (pre : RunG (UserCycle Rat fullInventory) i a s) (next : UserCycle Rat fullInventory s t) :
    ∃ p : RunStep, ∃ op align, p.pre = s ∧ p.post = t ∧ plan s.regs._PC = some (op,align) ∧
      Retired E P p op align := by
  obtain ⟨_,_,_,p,_,_,_,op,align,_,_,_,_,pos,edge,_,pc,r⟩ := log.lookup 0 k lt pre
  refine ⟨p,op,align,pos,?_,pc,r⟩
  subst s
  injection edge.2.2.2.2.2.1.symm.trans next.1

end CertiFFI.Card.Entry.Recorded
end
