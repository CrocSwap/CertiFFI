/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.JointQuietVariable
import CertiFFI.Card.Entry.CallSafety.StartFacts
import CertiFFI.Card.Entry.CallSafety.AccessWindow
/-! The step for a call through a pointer, shared by the examples in this folder. -/

open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Way LowFloats Home Site Behind Lent)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop} {s : State} {h : History} {pc : BitVec 64} {out : StateSnap}

/-- A call through a register whose address comes from any pointer entry (`.behind`, `.behindVar`), to a function that is described.
As in JointQuietVariable, but the rest is also told that this call was made. The rest must work for every return that the description allows. -/
theorem Rest.blrPointer {k room : Nat} {e : Entry} {rn : BitVec 5} {f : Far}
    {c : Library.Contract} {target : BitVec 64} {targets : List (BitVec 64)}
    {signs : Bool} {own : Own} (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room out) (there : ∃ i, E.code target i)
    (hit : fars[k]? = some f) (quiet : f.outside = .quiet) (entry : f.entry = e)
    (pointer : e.pointer = true) (aim : f.target = target) (place : pc ∈ f.places .call)
    (assume : ∀ v, Comes .quiet fars own E s e .call pc target h v →
      Owed E s e .call target room v → c.Owes room E v → Behaves .quiet signs .call c E room v own h)
    (owes : ∀ v, Through.Came E target pc s out v → c.Owes room E v)
    (rest : ∀ v d w, Through.Came E target pc s out v → Comes .quiet fars own E s e .call pc target h v → Owed E s e .call target room v → c.Gives v d → w.g = d.regs.gpr →
      (∀ q, Untagged q → w.V q = memory d q) → Behind room out (c.Changes v) w →
      Rest plan E scope fars Done s (⟨k, v, d, .none⟩ :: h) (pc + 4#64) w lands) :
    Rest plan E scope fars Done s h pc out lands := by
  intro u sofar here snap
  obtain ⟨v, calls, walk, regs, height, mem⟩ :=
    Through.stepBlr good det site.code there site.hrn site.reg here snap
  have ev : Through.Came E target pc s out v := ⟨calls.there, walk, regs, height, mem⟩
  have link := ev.link
  have goes : Goes E f.entry false f.target u v := by rw [entry, aim]; exact Goes.ofCall pointer calls
  have arr : Comes .quiet fars own E s e .call pc target h v := ⟨u, sofar.passed, here, Goes.ofCall pointer calls, walk⟩
  have due : Owed E s e .call target room v := ⟨There.ofCall pointer calls.there, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume,
      by rw [height]; exact site.stack.carry walk, by rw [height]; exact site.level⟩
  have behaves := assume v arr due (owes v ev)
  have atPlace : u.regs._PC ∈ f.places .call := by rw [here.1]; exact place
  refine .far (how := .call) hit (by decide) atPlace goes (fun no => by rw [entry, pointer] at no; cases no)
    (height ▸ site.below) (by rw [quiet]; exact behaves.1) ?_
  rw [quiet]
  intro d r came
  obtain rfl : r = Dealt.none := came.2
  obtain ⟨back, _⟩ : Library.Back c E room v d ∧ (signs = true → Pac.SameKey v d) := behaves.2 d .none came
  classical
  let w : StateSnap := ⟨d.regs.gpr, out.sp, none, fun q => if Untagged q then memory d q else out.V q⟩
  have plain : ∀ q, Untagged q → w.V q = memory d q := fun q h => ite_eq_left h
  refine rest v d w ev arr due back.gives rfl plain ⟨rfl, ?_, ?_⟩ d
    ⟨sofar.noHeap, sofar.passed.back (how := .call) hit (by decide) atPlace goes
      (by rw [quiet]; exact came), low_trans (low_trans sofar.floats (low_run calls.step)) back.float⟩
    (link ▸ back.ready) ⟨walk.trans back.walk, rfl, back.sp.trans height, trivial, fun q h => (plain q h).symm⟩
  · exact fun j hj ge ne => (back.saved j hj ge ne).trans (ev.reg j hj ne)
  · intro q no far
    by_cases h : Untagged q
    · refine (plain q h).trans ((back.same q h no ?_).trans (mem q h))
      unfold Library.Stack
      rw [height]
      exact far
    · exact ite_eq_right h
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
