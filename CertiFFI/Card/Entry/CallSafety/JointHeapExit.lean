/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeapJump
import CertiFFI.Card.Entry.CallSafety.JointClaimExitCall
/-! Three rules for a function that deals with new blocks and may leave for good, as one that ends the program when `malloc` gives NULL.
  `HeapRest.ends_exit`  the beginning, in the words of `Ends`
  `HeapRest.leave`      the plain jump to an exit
  `HeapRest.leaveCall`  the call at which the statement ends
In both the first instruction of the exit has not run. `NoFar` is asked of the exits, too: `Header.fars` holds them, and `ExitsOutside` keeps them out of the compared code.
Only for functions without vector registers. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
variable {plan : AccessPlan} {E : Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {own : Own} {Done : History → State → Prop} {s origin : State} {h : History} {pc : BitVec 64} {out : StateSnap}
  {base target : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}

/-- The beginning, for a function with assumed ones and exits, without vector registers. -/
theorem HeapRest.ends_exit (own : Own) {far : Far} {more : List Far} {Good : (full : Bool) → History → State → Prop} (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → HeapRest plan E scope (far :: more) own (Good true) s s [] pc out) :
    Ends false (far :: more) true [] none plan (fun _ => E) s scope Good :=
  fun _ low link => ((rest low link).start here snap).mono fun _ _ d => ⟨nofun, d⟩

/-- The jump to an exit. `post`: what the claim asks there. -/
theorem HeapRest.leave (caller : Layout.Placed plan E base t width) (there : ∃ w, E.code target w) (good : E.Safe) (det : CodeDet E.code) (ok : KnownCall.tailOK base t i target = true)
    (post : ∀ v, At E target v → LowFloats s v → StaysFor own.leaves s origin → atSnap origin { out with fl := none } v → Done h v) :
    HeapRest plan E scope fars own Done s origin h (Layout.pc base t i) out := by
  intro u prev here snap
  obtain ⟨v, moved, log, atV, after⟩ := jumpOut (scope := scope h) caller there good det ok here snap
  exact .own (t := v) ⟨moved, .inl log⟩ (.done (post v atV (low_trans prev.floats (low_run moved)) prev.stays after))

/-- The call at which the statement ends. x30 holds the address behind it. -/
theorem HeapRest.leaveCall (caller : Layout.Placed plan E base t width) (there : ∃ w, E.code target w) (good : E.Safe) (det : CodeDet E.code) (ok : callOutOK base t i target = true)
    (post : ∀ v, At E target v → LowFloats s v → StaysFor own.leaves s origin → atSnap origin (Return.link (Layout.pc base t i) out) v → Done h v) :
    HeapRest plan E scope fars own Done s origin h (Layout.pc base t i) out := by
  intro u prev here snap
  obtain ⟨v, moved, log, atV, after⟩ := callOut (scope := scope h) caller there good det ok here snap
  exact .own (t := v) ⟨moved, .inl log⟩ (.done (post v atV (low_trans prev.floats (low_run moved)) prev.stays after))
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
