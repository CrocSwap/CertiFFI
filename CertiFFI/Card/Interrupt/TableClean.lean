/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Allowed
public import CertiFFI.Card.Walk.Step

open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public section
namespace CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {a : Table} {s t : State} {p : RunStep} {i main : Nat} {k : LinuxK}

theorem tablePost (run : a.Run 1 p.pre t) (edge : cycleEdge main k p .user k) :
    p.post = t := by
  obtain ⟨xs,ks,os,path,len,_⟩ := run.path main k
  obtain ⟨_,_,_,_,_,cy,_⟩ := edge
  cases path with
  | nil => cases len
  | @cons _ _ _ _ _ q _ tail _ _ eq step rest =>
    have nil : tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at len; omega)
    subst tail
    cases rest
    obtain ⟨_,_,_,_,_,other,_⟩ := show cycleEdge _ _ _ _ _ from step
    rw [eq] at other
    unfold SailCycleV42 at cy other
    rw [cy] at other
    injection other

theorem tableClean (block : a.Block s i 1) (row : a.At s i p.pre)
    (edge : cycleEdge main k p .user k) (same : a.view i = a.view (i+1)) :
    ∀ v : VA, Untagged v → userMem p.pre v = userMem p.post v := by
  obtain ⟨t,run,next⟩ := block _ row
  intro v lo
  have h := row.view v lo
  have post := next.view v lo
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,same] at h
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset] at post
  rw [tablePost run edge]
  exact h.trans post.symm

end CertiFFI.Card.Interrupt
end
