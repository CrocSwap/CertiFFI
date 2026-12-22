/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.FormReplay
public import CertiFFI.Card.Walk.EnvelopeSys

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Region
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A segment certificate records the actual path and the row obligation at each
visit. The first segment may skip the independently certified entry instruction. -/
def VisitRows (E : Env) (main : Nat) (k : LinuxK) (Q : RunStep → BitVec 32 → Prop)
    (skip : Nat) (s t : State) : Prop :=
  ∃ xs ks os, PathOf (cycleEdge main) k s xs ks os k t ∧
    (∀ p ∈ xs, Within E p) ∧
    ∀ p ∈ xs.drop skip, ∀ w, Cursor E.code p.pre p.pre.regs._PC w → Q p w

variable {E : Env} {main skip : Nat} {k : LinuxK} {s t u : State}
  {Q : RunStep → BitVec 32 → Prop}

theorem VisitRows.append (a : VisitRows E main k Q skip s t)
    (b : VisitRows E main k Q 0 t u) : VisitRows E main k Q skip s u := by
  obtain ⟨xs,_,_,front,hx,rx⟩ := a
  obtain ⟨ys,_,_,back,hy,ry⟩ := b
  obtain ⟨_,_,path⟩ := Table.concat front back
  refine ⟨_,_,_,path,fun p hp => (List.mem_append.mp hp).elim (hx p) (hy p),?_⟩
  intro p hp
  rw [List.drop_append] at hp
  rcases List.mem_append.mp hp with l | r
  · exact rx p l
  · exact ry p (by simpa using List.mem_of_mem_drop r)

theorem VisitRows.returning {xs ks os} (a : VisitRows E main k Q skip s t)
    (stop : t.regs._PC = E.ret)
    (path : PathOf (cycleEdge main) k s xs ks os k u)
    (each : ∀ p ∈ xs, Within E p) (done : u.regs._PC = E.ret) :
    ∀ p ∈ xs.drop skip, ∀ w, Cursor E.code p.pre p.pre.regs._PC w → Q p w := by
  obtain ⟨_,_,_,source,inside,rows⟩ := a
  rw [sameReturningSteps path source each inside done stop]
  exact rows

/-- Cursors at one visit agree because both read the same four bytes. -/
theorem cursorWordEq {pc : BitVec 64} {w v : BitVec 32}
    (a : Cursor E.code s pc w) (b : Cursor E.code s pc v) : w = v := by
  obtain ⟨_,_,_,_,rfl,a0,a1,a2,a3,_⟩ := a.ready.code
  obtain ⟨_,_,_,_,rfl,b0,b1,b2,b3,_⟩ := b.ready.code
  rw [Option.some.inj (a0.symm.trans b0), Option.some.inj (a1.symm.trans b1),
      Option.some.inj (a2.symm.trans b2), Option.some.inj (a3.symm.trans b3)]

theorem Sites.visitRows {n : Nat} (sites : Sites E main k Q n s t)
    (run : SysRun E n s t) : VisitRows E main k Q 0 s t := by
  obtain ⟨_,_,_,path,len,each⟩ := run.path main k
  refine ⟨_,_,_,path,each,?_⟩
  intro p hp w cur
  obtain ⟨v,other,row⟩ := sites.onPath path len p (by simpa using hp)
  rw [cursorWordEq (E := E) cur other]
  exact row

theorem SysRun.entryRows (run : SysRun E 1 s t) :
    VisitRows E main k Q 1 s t := by
  obtain ⟨_,_,_,path,len,each⟩ := run.path main k
  refine ⟨_,_,_,path,each,?_⟩
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq len)]
  simp

/-- A single certified first return covers all returning walks. The supplied
count and the candidate's count need not be related by a separate hypothesis. -/
theorem VisitRows.allReturns (a : VisitRows E main k Q 1 s t)
    (stop : t.regs._PC = E.ret) :
    ∀ n u, Run E n s u → u.regs._PC = E.ret →
      ∀ xs ks os, PathOf (cycleEdge main) k s xs ks os k u → xs.length = n →
      (∀ p ∈ xs, Within E p) →
      ∀ p ∈ xs.tail, ∀ w, Cursor E.code p.pre p.pre.regs._PC w → Q p w := by
  intro n u _ done xs ks os path _ each
  simpa only [List.drop_one] using a.returning stop path each done

end CertiFFI.Card.Walk.Region
end
