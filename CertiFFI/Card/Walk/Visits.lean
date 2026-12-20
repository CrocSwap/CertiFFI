/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Run

/-! Carry a local obligation along a finite uninterrupted execution.
The witness is a path of real cycles. The predicate can depend on both
endpoints and the running thread, including at a callee boundary. -/
@[expose] public section
namespace CertiFFI.Card.Walk
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std (State)
set_option autoImplicit false

def Visits (main : Nat) (k : LinuxK) (Q : RunStep → Prop) (s t : State) : Prop :=
  ∃ xs ks os, PathOf (cycleEdge main) k s xs ks os k t ∧ ∀ p ∈ xs, Q p

variable {main : Nat} {k : LinuxK} {Q R : RunStep → Prop} {s t u : State}
  {xs : List RunStep} {ks : List LinuxK} {os : List OSWitness.Standard.V1ProcessFrame.Source}

private theorem edgeOfMem {l : LinuxK}
    (path : PathOf (cycleEdge main) k s xs ks os l t) :
    ∀ p ∈ xs, cycleEdge main k p .user k := by
  induction path with
  | nil => simp
  | cons _ step _ ih =>
    intro p hp
    obtain ⟨rfl,_,_,_,rfl,_⟩ := show cycleEdge _ _ _ _ _ from step
    rcases List.mem_cons.mp hp with rfl|mem
    · exact step
    · exact ih p mem

theorem Visits.ofPath (path : PathOf (cycleEdge main) k s xs ks os k t)
    (all : ∀ p ∈ xs, cycleEdge main k p .user k → Q p) :
    Visits main k Q s t :=
  ⟨xs,ks,os,path,fun p hp => all p hp (edgeOfMem path p hp)⟩

theorem Visits.one (path : PathOf (cycleEdge main) k s xs ks os k t)
    (len : xs.length ≤ 1)
    (atSite : ∀ p : RunStep, p.pre = s → cycleEdge main k p .user k → Q p) :
    Visits main k Q s t := by
  apply ofPath path
  intro p hp
  cases path with
  | nil => cases hp
  | @cons _ _ _ _ _ q _ tail _ _ eq _ _ =>
    have nil : tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at len; omega)
    subst tail
    cases List.mem_singleton.mp hp
    exact atSite _ eq

theorem Visits.map (a : Visits main k Q s t)
    (f : ∀ p, cycleEdge main k p .user k → Q p → R p) : Visits main k R s t := by
  obtain ⟨_,_,_,path,h⟩ := a
  exact ofPath path fun p hp edge => f p edge (h p hp)

theorem Visits.append (a : Visits main k Q s t) (b : Visits main k Q t u) :
    Visits main k Q s u := by
  obtain ⟨xs,_,_,path,left⟩ := a
  obtain ⟨ys,_,_,next,right⟩ := b
  obtain ⟨ms,ns,join⟩ := Table.concat path next
  exact ⟨xs ++ ys,ms,ns,join,fun p hp => (List.mem_append.mp hp).elim (left p) (right p)⟩

theorem Table.Run.visits {a : Table} {n : Nat} (x : a.Run n s t)
    (site : ∀ i, i < a.len → ∀ p : RunStep, a.At s i p.pre →
      cycleEdge main k p .user k → Q p) : Visits main k Q s t := by
  obtain ⟨_,_,_,path,_,each⟩ := x.path main k
  apply Visits.ofPath path
  intro p hp
  obtain ⟨i,hi,cur⟩ := (each p hp).2.2.2
  exact site i hi p cur

end CertiFFI.Card.Walk
end
