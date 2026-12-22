/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedAgreement

/-! A contract ending after RET needs executable code at the caller continuation.
Hide the successor instead. If the functional path were longer, its first extra
cycle would arrive at the hidden PC. The lookahead cycle belongs to the caller
and does not enter the returned record or its count. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {E : Env} {k l j : LinuxK} {s t u : State}
  {xs ys : List RunStep} {ks ls : List LinuxK}
  {os ps : List OSWitness.Standard.V1ProcessFrame.Source}
  {dst stop : BitVec 64}

private theorem cyclePost {p q : RunStep} {o r} {k₁ k₂ : LinuxK}
    (x : cycleEdge 0 k p o k₁) (y : cycleEdge 0 l q r k₂) (eq : p.pre = q.pre) :
    p.post = q.post := by
  have cy := x.2.2.2.2.2.1
  have dy := y.2.2.2.2.2.1
  rw [eq] at cy
  unfold SailCycleV42 at cy dy
  injection cy.symm.trans dy

private theorem firstHit
    (a : PathOf (cycleEdge 0) k s xs ks os l t)
    (b : PathOf (cycleEdge 0) k s ys ls ps j u)
    (left : ∀ p ∈ xs, p.pre.regs._PC ≠ dst)
    (right : ∀ p ∈ ys, p.pre.regs._PC ≠ stop)
    (done : u.regs._PC = dst) (ne : dst ≠ stop)
    (advance : ∃ v, Run E 1 t v ∧ v.regs._PC = stop) :
    t = u := by
  induction a generalizing ys ls ps with
  | nil =>
    cases b with
    | nil => rfl
    | cons pre edge tail =>
      obtain ⟨v,run,pc⟩ := advance
      obtain ⟨zs,_,_,path,len,_⟩ := run.path 0 j
      cases zs with
      | nil => cases len
      | cons q more =>
        have empty : more = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
        subst more
        cases path with
        | cons eq step last =>
          cases last
          have hit := (congrArg (fun x : State => x.regs._PC)
            (cyclePost edge step (pre.trans eq.symm))).trans pc
          cases tail with
          | nil => exact False.elim (ne (done.symm.trans hit))
          | cons pos _ _ =>
            exact False.elim (right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              ((congrArg (fun x : State => x.regs._PC) pos).trans hit))
  | cons pre edge _ ih =>
    cases b with
    | nil => exact False.elim ((left _ (List.mem_cons_self ..)) (pre ▸ done))
    | cons eq next tail =>
      cases edge.2.2.2.2.1
      cases next.2.2.2.2.1
      rw [← cyclePost edge next (pre.trans eq.symm)] at tail
      exact ih tail (fun _ h => left _ (List.mem_cons_of_mem _ h))
        (fun _ h => right _ (List.mem_cons_of_mem _ h)) advance

theorem RecordedContract.withReturned {body plan : AccessPlan} {scope : BitVec 64 → Prop}
    {entry : BitVec 64} {P A Q R : State → Prop} (k : LinuxK)
    (startNe : entry ≠ stop) (ne : dst ≠ stop) (absent : body dst = none)
    (embed : ∀ addr row, body addr = some row → plan addr = some row)
    (walk : RecordedContract body E scope entry dst P R)
    (correct : Contract (stopAt E stop) entry dst A Q)
    (input : ∀ s, P s → A s)
    (advance : ∀ t, At E dst t → R t → ∃ v, Run E 1 t v ∧ v.regs._PC = stop) :
    RecordedContract plan E scope entry dst P (fun t => R t ∧ Q t) := by
  intro s start h
  obtain ⟨n,t,r,a,rt,log⟩ := walk s start h
  obtain ⟨_,u,f,b,qu⟩ := correct s (stopAt_at start startNe) (input s h)
  obtain ⟨_,_,_,left,_,each⟩ := log.visits 0 k
  obtain ⟨_,_,_,right,_,within⟩ := f.path 0 k
  have eq : t = u := by
    refine firstHit left right ?_ (fun p hp => (within p hp).1) b.1 ne (advance t a rt)
    intro p hp hit
    obtain ⟨_,_,_,_,pos,_⟩ := each p hp
    rw [hit,absent] at pos
    contradiction
  exact ⟨n,t,r,a,⟨rt,eq.symm ▸ qu⟩,log.extend embed⟩

private theorem sameEndpoint (a : PathOf (cycleEdge 0) k s xs ks os l t)
    (b : PathOf (cycleEdge 0) k s xs ls ps j u) : t = u := by
  induction a generalizing ls ps with
  | nil => cases b; rfl
  | cons _ edge _ ih =>
    cases b with
    | cons _ next tail =>
      cases edge.2.2.2.2.1
      cases next.2.2.2.2.1
      exact ih tail

/-- Reuse the functional post at the external terminal PC, with the original
recorded execution and its exact count. No fetch is required at this PC. -/
theorem terminalAgreement {m n : Nat} (k : LinuxK)
    (left : Run E m s t) (right : Run E n s u)
    (a : t.regs._PC = E.ret) (b : u.regs._PC = E.ret) : t = u ∧ m = n := by
  obtain ⟨xs,_,_,p,hx,each⟩ := left.path 0 k
  obtain ⟨ys,_,_,q,hy,all⟩ := right.path 0 k
  have eq := sameReturningSteps p q each all a b
  subst ys
  exact ⟨sameEndpoint p q,hx.symm.trans hy⟩

end CertiFFI.Card.Entry
end
