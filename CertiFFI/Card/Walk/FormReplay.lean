/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Region
public import CertiFFI.Card.Interrupt.Reference
public import CertiFFI.Card.Interrupt.Allowed
public import CertiFFI.Card.Interrupt.Step

/-! Replay evidence follows the actual uninterrupted cycles. A leaf can use its
prefix invariant to certify a different access on each visit to the same PC. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Region
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std (State)
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Interrupt.Replay (CleanSpan)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
set_option autoImplicit false

variable {E : Env} {main n m : Nat} {k l j : LinuxK} {s t u : State}
  {xs ys : List RunStep} {ks ls : List LinuxK}
  {os ps : List OSWitness.Standard.V1ProcessFrame.Source}
  {Q R : RunStep → BitVec 32 → Prop} {P : VA → Prop} {Config : LinuxK → State → Prop}

/-- The word used by the site proof must be the word at this visit. -/
def Site (E : Env) (Q : RunStep → BitVec 32 → Prop) (p : RunStep) : Prop :=
  ∃ w, Cursor E.code p.pre p.pre.regs._PC w ∧ Q p w

def Sites (E : Env) (main : Nat) (k : LinuxK) (Q : RunStep → BitVec 32 → Prop)
    (n : Nat) (s t : State) : Prop :=
  ∃ xs ks os, PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = n ∧
    ∀ p ∈ xs, Site E Q p

theorem Sites.refl : Sites E main k Q 0 s s :=
  ⟨[], [k], [], .nil _ _, rfl, fun _ h => by cases h⟩

theorem Sites.append (a : Sites E main k Q n s t) (b : Sites E main k Q m t u) :
    Sites E main k Q (n + m) s u := by
  obtain ⟨xs,_,_,left,len,h⟩ := a
  obtain ⟨ys,_,_,right,size,g⟩ := b
  obtain ⟨_,_,path⟩ := Table.concat left right
  exact ⟨_,_,_,path,by rw [List.length_append,len,size],
    fun p hp => (List.mem_append.mp hp).elim (h p) (g p)⟩

theorem Sites.map (a : Sites E main k Q n s t) (f : ∀ p w, Q p w → R p w) :
    Sites E main k R n s t := by
  obtain ⟨_,_,_,path,len,h⟩ := a
  refine ⟨_,_,_,path,len,fun p hp => ?_⟩
  obtain ⟨w,cur,q⟩ := h p hp
  exact ⟨w,cur,f p w q⟩

theorem beforeVisit (path : PathOf (cycleEdge main) k s xs ks os l t)
    {p : RunStep} (mem : p ∈ xs) :
    ∃ ys ls ps, PathOf (cycleEdge main) k s ys ls ps k p.pre ∧
      ys.length < xs.length ∧ cycleEdge main k p .user k := by
  induction path with
  | nil => cases mem
  | cons pre edge _ ih =>
    obtain ⟨rfl,_,_,_,rfl,_⟩ := show cycleEdge _ _ _ _ _ from edge
    rcases List.mem_cons.mp mem with rfl | h
    · cases pre
      exact ⟨[],_,_,.nil _ _,Nat.zero_lt_succ _,edge⟩
    obtain ⟨_,_,_,part,lt,e⟩ := ih h
    exact ⟨_,_,_,.cons pre edge part,Nat.succ_lt_succ lt,e⟩

theorem Sites.ofPath (path : PathOf (cycleEdge main) k s xs ks os k t)
    (len : xs.length = n) (each : ∀ p ∈ xs, Within E p)
    (atVisit : ∀ i < n, ∀ p : RunStep,
      (∃ ys ls ps, PathOf (cycleEdge main) k s ys ls ps k p.pre ∧ ys.length = i) →
      Within E p → cycleEdge main k p .user k → Site E Q p) :
    Sites E main k Q n s t := by
  refine ⟨_,_,_,path,len,fun p hp => ?_⟩
  obtain ⟨ys,_,_,part,lt,e⟩ := beforeVisit path hp
  exact atVisit ys.length (by rw [← len]; exact lt) p ⟨_,_,_,part,rfl⟩ (each p hp) e

theorem Run.sites (run : Run E n s t)
    (atVisit : ∀ i < n, ∀ p : RunStep,
      (∃ ys ls ps, PathOf (cycleEdge main) k s ys ls ps k p.pre ∧ ys.length = i) →
      Within E p → cycleEdge main k p .user k → Site E Q p) :
    Sites E main k Q n s t := by
  obtain ⟨_,_,_,path,len,each⟩ := run.path main k
  exact Sites.ofPath path len each atVisit

theorem Sites.one (run : Run E 1 s t)
    (site : ∀ p : RunStep, p.pre = s → Within E p → cycleEdge main k p .user k → Site E Q p) :
    Sites E main k Q 1 s t := by
  apply run.sites
  rintro i hi p ⟨ys,_,_,path,len⟩
  have nil : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ys
  cases path
  exact site p rfl

private theorem sameVisit {p q : RunStep} {o r} {k₁ k₂ : LinuxK}
    (x : cycleEdge main k₁ p o k₁) (y : cycleEdge main k₂ q r k₂) (h : p.pre = q.pre) : p = q := by
  have cy := x.2.2.2.2.2.1
  have dy := y.2.2.2.2.2.1
  rw [h] at cy
  unfold SailCycleV42 at cy dy
  have post : p.post = q.post := by injection cy.symm.trans dy
  have tid := x.2.1.trans y.2.1.symm
  have kind := x.2.2.1.trans y.2.2.1.symm
  have env := x.2.2.2.1.trans y.2.2.2.1.symm
  cases p; cases q
  simp_all only

/-- Two runs from the same state that stop at their first return have exactly
the same visits, including all repetitions. No count equality is assumed. -/
theorem sameStoppingSteps {dst : BitVec 64} (a : PathOf (cycleEdge main) k s xs ks os l t)
    (b : PathOf (cycleEdge main) k s ys ls ps j u)
    (left : ∀ p ∈ xs, p.pre.regs._PC ≠ dst) (right : ∀ p ∈ ys, p.pre.regs._PC ≠ dst)
    (stop : t.regs._PC = dst) (done : u.regs._PC = dst) : xs = ys := by
  induction a generalizing ys ls ps with
  | nil =>
    cases b with
    | nil => rfl
    | cons pre _ _ =>
      exact False.elim ((right _ (List.mem_cons_self ..)) (pre ▸ stop))
  | cons pre edge _ ih =>
    cases b with
    | nil => exact False.elim ((left _ (List.mem_cons_self ..)) (pre ▸ done))
    | cons eq next tail =>
      cases edge.2.2.2.2.1
      cases next.2.2.2.2.1
      cases sameVisit edge next (pre.trans eq.symm)
      exact congrArg (List.cons _) (ih tail
        (fun _ h => left _ (List.mem_cons_of_mem _ h))
        (fun _ h => right _ (List.mem_cons_of_mem _ h)) stop)

/-- Two runs from the same state that stop at their first return have exactly
the same visits, including all repetitions. No count equality is assumed. -/
theorem sameReturningSteps (a : PathOf (cycleEdge main) k s xs ks os l t)
    (b : PathOf (cycleEdge main) k s ys ls ps j u)
    (left : ∀ p ∈ xs, Within E p) (right : ∀ p ∈ ys, Within E p)
    (stop : t.regs._PC = E.ret) (done : u.regs._PC = E.ret) : xs = ys :=
  sameStoppingSteps a b (fun p h => (left p h).1) (fun p h => (right p h).1) stop done

private theorem sameSteps (a : PathOf (cycleEdge main) k s xs ks os l t)
    (b : PathOf (cycleEdge main) k s ys ls ps j u) (len : xs.length = ys.length) :
    xs = ys := by
  induction a generalizing ys ls ps with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons pre left _ ih =>
    cases b with
    | nil => cases len
    | cons eq right tail =>
      cases left.2.2.2.2.1
      cases right.2.2.2.2.1
      cases sameVisit left right (pre.trans eq.symm)
      exact congrArg (List.cons _) (ih tail (Nat.succ.inj len))

theorem Sites.onPath (a : Sites E main k Q n s t)
    (path : PathOf (cycleEdge main) k s xs ks os k t) (len : xs.length = n) :
    ∀ p ∈ xs, Site E Q p := by
  obtain ⟨_,_,_,other,size,h⟩ := a
  rw [sameSteps path other (len.trans size.symm)]
  exact h

/-- A run that starts with `BTYPE = 0` has it before every step, if its steps clear it. -/
theorem clearBefore (path : PathOf (cycleEdge main) k s xs ks os l t) (clears : E.clears)
    (start : s.regs.PSTATE.BTYPE = 0#2) (each : ∀ p ∈ xs, Within E p) :
    ∀ p ∈ xs, p.pre.regs.PSTATE.BTYPE = 0#2 := by
  induction path with
  | nil => intro p hp; cases hp
  | cons pre _ _ ih =>
    intro q hq
    obtain ⟨_,_,_,_,_,clear⟩ := each _ List.mem_cons_self
    rcases List.mem_cons.mp hq with rfl | h
    · rw [pre]; exact start
    · exact ih (clear clears) (fun r hr => each r (List.mem_cons_of_mem _ hr)) q h

private theorem clearEnd (path : PathOf (cycleEdge main) k s xs ks os l t) (clears : E.clears)
    (each : ∀ p ∈ xs, Within E p) (start : xs = [] → s.regs.PSTATE.BTYPE = 0#2) :
    t.regs.PSTATE.BTYPE = 0#2 := by
  induction path with
  | nil => exact start rfl
  | cons _ _ _ ih =>
    obtain ⟨_,_,_,_,_,clear⟩ := each _ List.mem_cons_self
    exact ih (fun r hr => each r (List.mem_cons_of_mem _ hr)) (fun _ => clear clears)

/-- A run that moves the PC ends with `BTYPE = 0`, if its steps clear it. -/
theorem Run.zeroAfter (run : Run E n s t) (main : Nat) (k : LinuxK) (clears : E.clears)
    (move : s.regs._PC ≠ t.regs._PC) : t.regs.PSTATE.BTYPE = 0#2 := by
  obtain ⟨xs,ks,os,path,_,each⟩ := run.path main k
  refine clearEnd path clears each fun e => ?_
  subst e
  cases path
  exact absurd rfl move

/-- The frame and reference cycle discharge the instruction fetch obligations.
The decoder consumes the very same cursor and site evidence, including for system words. -/
theorem Sites.forms (a : Sites E main k Q n s t)
    (code : ∀ pc, E.region pc → pc.toNat + 4 ≤ 2 ^ 55 ∧
      ∀ i < 4, P (pc + BitVec.ofNat 64 i) ∧ ¬ TagClosed E.writes (pc + BitVec.ofNat 64 i))
    (decode : ∀ p w, Reference P p w → CleanSpan p p.pre.regs._PC 4 →
      Cursor E.code p.pre p.pre.regs._PC w → p.pre.regs.PSTATE.BTYPE = 0#2 → Q p w →
      Form P Config k p)
    (clears : E.clears) (start : s.regs.PSTATE.BTYPE = 0#2)
    (path : PathOf (cycleEdge main) k s xs ks os k t) (len : xs.length = n)
    (each : ∀ p ∈ xs, Within E p) :
    ∀ p ∈ xs, cycleEdge main k p .user k → Form P Config k p := by
  intro p hp edge
  obtain ⟨w,cur,q⟩ := a.onPath path len p hp
  obtain ⟨low,bytes⟩ := code _ (each p hp).2.1
  have ref : Reference P p w := Reference.ofReady cur.ready edge low (fun i hi => (bytes i hi).1)
  apply decode p w ref _ cur (clearBefore path clears start each p hp) q
  intro i hi
  exact ((each p hp).2.2.1 _ (ref.byteLow hi) (bytes i hi).2).symm

end CertiFFI.Card.Walk.Region
end
