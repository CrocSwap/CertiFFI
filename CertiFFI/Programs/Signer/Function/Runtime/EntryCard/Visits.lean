/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Visits
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Transfer
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Supply

@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Card.Walk (Visits Table cycleEdge)
open IsaWitness.Std (State)
open CertiFFI.Card.Rules.Release.Export.KitMem (OwnWritesView TagClosed)
set_option autoImplicit false


variable {main N : Nat} {k : LinuxK} {P : VA → Prop} {Config : LinuxK → State → Prop}
  {s t : State} {ret : VA} {W : List RunStep → VA → Prop} {post : State → Prop}

/-- A local interruption obligation on each cycle of a single pure path. -/
abbrev Supplied (main : Nat) (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) := Visits main k (Supply P Config k)

/-- The supporting execution and progress witness need not have been
constructed together. Determinism identifies every first-return prefix. -/
theorem coverageOfVisits (pureRun : progress main N ret W post k s)
    (path : Supplied main P Config k s t) (done : CardReturned ret t) :
    Coverage main P Config k s ret := by
  obtain ⟨xs,_,_,_,ref,_,last,first,_⟩ := pureRun
  obtain ⟨ps,ks,os,full,each⟩ := path
  apply (coverage_iff_supported ref last first).mpr
  intro p hp
  exact each p ((userPrefix (main := main) full done ref first).subset hp)

/-- A supplied callee may be spliced into a different proof of the
same first return without identifying any intermediate witnesses. -/
theorem suppliedOfCoverage (cover : Coverage main P Config k s ret)
    {xs ks os} (path : PathOf (user main) k s xs ks os k t)
    (last : CardReturned ret t) (first : ∀ p ∈ xs, ¬ CardReturned ret p.pre) :
    Supplied main P Config k s t :=
  ⟨xs,ks,os,path,(coverage_iff_supported path last first).mp cover⟩

/-- A table supplies the reference instruction's cursor and row, with
translation and control transport rooted at the actual function entry. -/
def TableForms (a : Table) (main : Nat) (P : VA → Prop) (Config : LinuxK → State → Prop)
    (k : LinuxK) (s : State) : Prop :=
  ∀ i, i < a.len → ∀ p : RunStep, a.At s i p.pre →
    OwnWritesView p.pre p.post (TagClosed a.writes) → cycleEdge main k p .user k →
    CertiFFI.Card.Interrupt.Form P Config k p

theorem TableForms.supplied {a : Table} (forms : TableForms a main P Config k s)
    (run : a.Run N s t) : Supplied main P Config k s t := by
  obtain ⟨_,_,_,path,_,each⟩ := run.path main k
  apply Visits.ofPath path
  intro p hp step
  obtain ⟨_,_,frame,i,hi,cur⟩ := each p hp
  exact supplyOfForm (forms i hi p cur frame step)

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
