/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.KnownCall
/-! Two more rules for a proof with the joint claim: a function that may leave for good by a plain jump, for example into a function that raises an error and never comes back.
  `Rest.ends_exit`  the beginning, with or without assumed functions
  `Rest.leave`      the jump to an exit; its first instruction has not run -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {fars : List Far} {lands : List (BitVec 64)} {Done : History → State → Prop} {s : State} {h : History} {pc : BitVec 64} {out : StateSnap}

/-- `KnownCall.tail` for a target of which Lean knows only that code stands there. -/
theorem jumpOut {base target : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat} {u : State} (caller : Layout.Placed plan E base t width) (there : ∃ w, E.code target w)
    (good : E.Safe) (det : CodeDet E.code) (ok : KnownCall.tailOK base t i target = true) (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u) :
    ∃ v, Run E 1 u v ∧ Recorded plan E scope 1 u v ∧ At E target v ∧ atSnap s { out with fl := none } v := by
  simp only [KnownCall.tailOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨fit, continues⟩, plain⟩, goal⟩ := ok
  have hi := of_decide_eq_true fit
  obtain ⟨w, entry⟩ := there
  split at goal
  · rename_i imm op
    have dest := of_decide_eq_true goal
    have valid := caller.valid i hi
    have cf := valid.classified
    have enc := valid.encoded
    have mem := caller.code i hi
    have placed := caller.planAt i hi
    rw [op] at cf enc placed
    change classifyForm (t.words i) = some Branch.B.form at cf
    change Branch.B.encode imm = t.words i at enc
    rw [← enc] at cf mem continues plain
    have low : (Table.destination (Layout.pc base t i) imm).toNat < 2^55 := by
      rw [dest]
      have := good.low _ _ entry
      omega
    have nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Branch.B.encode imm) = true := by
      unfold IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
      rw [cf]
      decide +kernel
    rw [← dest] at entry
    obtain ⟨v, moved, atV, after, log⟩ := Recorded.jump (P := scope) good det imm mem entry placed (continues_of_ok continues) (of_decide_eq_true plain) nr cf low rfl cursor snap
    exact ⟨v, moved, log, dest ▸ atV, after⟩
  · cases goal

/-- The beginning for a function with exits, without vector registers. -/
theorem Rest.ends_exit {all : List Area} {Good : (full : Bool) → History → State → Prop} (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → Rest plan E (InAreas all) fars (Good true) s [] pc out lands)
    (noHeap : fars.any (·.outside.allocates) = false := by rfl) :
    Ends false fars true lands none plan (fun _ => E) s (fun _ => InAreas all) Good := by
  cases fars <;> cases lands <;> exact fun _ low link => (rest low link).start_vector here snap noHeap

/-- The jump to an exit. `post`: what the claim asks there. -/
theorem Rest.leave {base target : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat} (caller : Layout.Placed plan E base t width) (there : ∃ w, E.code target w)
    (good : E.Safe) (det : CodeDet E.code) (ok : KnownCall.tailOK base t i target = true)
    (post : ∀ v, At E target v → LowFloats s v → atSnap s { out with fl := none } v → Done h v) : Rest plan E scope fars Done s h (Layout.pc base t i) out lands := by
  intro u sofar here snap
  obtain ⟨v, moved, log, there, after⟩ := jumpOut (scope := scope) caller there good det ok here snap
  exact .own (t := v) ⟨moved, .inl log⟩ (.done (post v there (low_trans sofar.floats (low_run moved)) after))
abbrev exitHeader (f : Code) : Header :=
  { code := fun _ => f, kept := 18, answer := .void, exits := [⟨16, .void⟩] }

/-- A single exit with no allocator. The old exit conditions suffice. -/
theorem exit_no_heap (f : Code) (base : BitVec 64) (own : Own) (m : (exitHeader f).Held)
    (n : Nat) (all : List Area) (t : State) (left : (exitHeader f).Left)
    (old : ∃ g d fl V, atState s g (below s d) fl V t ∧ d ≤ n ∧ d % 16 = 0 ∧
       Answer.Holds s g .void () (lengths [] m.arrays) ∧ OthersUnchanged s all V ∧ left.Holds base own.errno s V m) :
    (exitHeader f).Holds base s own m n all [] h t (.leaves ⟨0, Nat.zero_lt_succ 0⟩ () left) := by
  obtain ⟨g, d, fl, V, rest⟩ := old
  exact ⟨g, d, fl, V, tells_quiet _ rfl _ _ _ _, rest⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
