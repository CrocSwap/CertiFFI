/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimExits
import CertiFFI.Card.Entry.CallSafety.JumpStep
import CertiFFI.Card.Entry.CallSafety.ThroughStep
import CertiFFI.Card.Entry.CallSafety.ThroughRules
import CertiFFI.Card.Walk.Unguarded
/-! Rules of the joint claim for a register jump into our OWN code: `br` to a block of the same function or into a known one, `blr` to a known function. Backwards, as in JointClaimRules:
  `Rest.landBr`   over a `br`; registers and memory stay
  `Rest.landBlr`  over a `blr`; x30 is the address behind it
  `Rest.retOwn`   over the `ret` of the known function, back behind the `blr`
The target needs `named`: it is one of the places in `lands`, and `page`: it is not on a guarded page, from `Header.landing` of the claim. The beginning is `Rest.ends_land`, with or without assumed functions; none of them may be an allocator, see JointHeapLand for calls that can change page tables. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Way LowFloats Home)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop} {s : State} {h : History} {pc : BitVec 64} {out : StateSnap}

/-- Behind a `br`, on a page that is not guarded, every instruction may stand. -/
theorem landed_br {target : BitVec 64} {v : State} (l : Through.LandedByJump E target v) (page : el0FetchGuarded? (seeReset v) target = some false) : At E target v := by
  obtain ⟨here, _, w, code, ready, small_, sep, image⟩ := l
  exact ⟨here, w, code, ⟨ready, small_, .inr (by rw [← IsaWitness.Release.Export.IndirectBranch.fetchGuarded_seeReset, here]; exact page), sep, image⟩⟩
/-- WRONG CASE: behind a `br` on a page that IS guarded we have no `At`. So `Landing` can't be shown there, and no proof goes on. -/
theorem not_landed_br {target : BitVec 64} {v : State} (l : Through.LandedByJump E target v) (page : el0FetchGuarded? (seeReset v) target = some true) : ¬ At E target v := by
  rintro ⟨here, _, _, cur⟩
  rcases cur.bt with zero | open_
  · rcases l.2.1 with b | b <;> rw [b] at zero <;> exact absurd zero (by decide)
  · rw [← IsaWitness.Release.Export.IndirectBranch.fetchGuarded_seeReset, here, page] at open_
    exact absurd open_ (by decide)
/-- The same behind a `blr`. -/
theorem not_landed_blr {target : BitVec 64} {v : State} (l : Through.Landed E target v) (page : el0FetchGuarded? (seeReset v) target = some true) : ¬ At E target v := by
  rintro ⟨here, _, _, cur⟩
  rcases cur.bt with zero | open_
  · rw [l.2.1] at zero; exact absurd zero (by decide)
  · rw [← IsaWitness.Release.Export.IndirectBranch.fetchGuarded_seeReset, here, page] at open_
    exact absurd open_ (by decide)

/-- The beginning for a function with landing places, without vector registers. -/
theorem Rest.ends_land {all : List Area} {exits : Bool} {place : BitVec 64} {more : List (BitVec 64)} {Good : (full : Bool) → History → State → Prop} (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → Rest plan E (InAreas all) fars (Good true) s [] pc out (place :: more))
    (noHeap : fars.any (·.outside.allocates) = false := by rfl) :
    Ends false fars exits (place :: more) none plan (fun _ => E) s (fun _ => InAreas all) Good := by
  cases fars <;> cases exits <;> exact fun _ low link => (rest low link).start_vector here snap noHeap

/-- WRONG CASE: a landing that the claim does not name. The same jump, 4 bytes further, is no step of the claim. -/
theorem not_named {lands : List (BitVec 64)} {u v : State} (other : v.regs._PC ∉ lands) : ¬ Landing plan E lands u v := fun l => by
  obtain ⟨_, named, here, _⟩ := l.there
  exact other (here ▸ named)

/-- Over a `br` into our own code. -/
theorem Rest.landBr {target : BitVec 64} {rn : BitVec 5} {d : Nat} (good : E.Safe) (det : CodeDet E.code) (code : E.code pc (Branch.BR.encode ⟨rn⟩)) (placed : plan pc = some (.br ⟨rn⟩, d))
    (there : ∃ w, E.code target w) (register : rn.toNat < 31) (holds : out.g[rn.toNat] = target) (named : target ∈ lands) (page : el0FetchGuarded? (seeReset s) target = some false)
    (rest : Rest plan E scope fars Done s h target { out with fl := none } lands) : Rest plan E scope fars Done s h pc out lands := by
  intro u sofar here snap
  obtain ⟨v, jumps, walk, regs, height, mem⟩ := Through.stepBr good det code there register holds here snap
  have at_ : At E target v := landed_br jumps.there (walk.unguarded page)
  refine .land (v := v) ⟨⟨rn, d, .inl ⟨by rw [here.1]; exact placed, by rw [here.1]; exact code⟩⟩, jumps.step, _, named, at_⟩ (rest v ⟨sofar.noHeap, sofar.passed.way sofar.noHeap (Library.quiet (E := Through.anyBranch E) jumps.step), low_trans sofar.floats (low_run jumps.step)⟩ at_ ?_)
  exact ⟨walk, regs, height, trivial, mem⟩

/-- Over a `blr` to a function that Lean knows. It comes back by its `ret`, an ordinary own step to `pc + 4`. -/
theorem Rest.landBlr {target : BitVec 64} {rn : BitVec 5} {d : Nat} (good : E.Safe) (det : CodeDet E.code) (code : E.code pc (Branch.BLR.encode ⟨rn⟩)) (placed : plan pc = some (.blr ⟨rn⟩, d))
    (there : ∃ w, E.code target w) (register : rn.toNat < 31) (holds : out.g[rn.toNat] = target) (named : target ∈ lands) (page : el0FetchGuarded? (seeReset s) target = some false)
    (rest : Rest plan E scope fars Done s h target { out with g := out.g.set 30 (pc + 4#64) (by decide), fl := none } lands) : Rest plan E scope fars Done s h pc out lands := by
  intro u sofar here snap
  obtain ⟨v, calls, walk, regs, height, mem⟩ := Through.stepBlr good det code there register holds here snap
  have at_ : At E target v := calls.there.at_ (walk.unguarded page)
  refine .land (v := v) ⟨⟨rn, d, .inr ⟨by rw [here.1]; exact placed, by rw [here.1]; exact code⟩⟩, calls.step, _, named, at_⟩ (rest v ⟨sofar.noHeap, sofar.passed.way sofar.noHeap (Library.quiet (E := Through.anyBranch E) calls.step), low_trans sofar.floats (low_run calls.step)⟩ at_ ?_)
  exact ⟨walk, regs, height, trivial, mem⟩

/-- Over the `ret` of a known function, back into our own code: an ordinary own step. -/
theorem Rest.retOwn {target : BitVec 64} (good : E.Safe) (det : CodeDet E.code) (ret : Return.RetRow plan E pc) (there : ∃ w, E.code target w) (lr : out.g[30] = target)
    (rest : Rest plan E scope fars Done s h target out lands) : Rest plan E scope fars Done s h pc out lands := .known fun u here snap => by
  obtain ⟨v, moved, at_, same, log⟩ := Return.internal (scope := scope) good det ret there here snap lr
  exact ⟨1, v, target, out, moved, log, at_, same, rest⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
