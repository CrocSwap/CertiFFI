/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
/-! Trials for `nofun` with an empty list (NoMember.lean): the short way for the assumed functions, within a small limit of steps, and Lean's own way for everything else. -/
namespace CertiFFI.Card.Tests.JointClaim.NoMember
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false
def none_ : List Joint.Assumption := []
section
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxHeartbeats 2000
/-- The list stands behind a definition. Lean's own `nofun` needs more than 80,000 steps for this one. -/
theorem short : ∀ a ∈ none_, a.room = 3 := nofun
theorem third_binder : ∀ (k : Nat) (a : Assumption), a.room = k → a ∈ none_ → k = 3 := nofun
theorem inside : (∀ a ∈ none_, a.room = 3) ∧ ∀ a ∈ none_, ∀ d ∈ a.calls, d = 0 := ⟨nofun, nofun⟩
/-! No list, or one with a member: Lean's own `nofun`. -/
theorem no_member : ¬ (1 : Nat) ∈ [2] := nofun
theorem no_number : ∀ x : Fin 0, x = x := nofun
theorem no_successor : ∀ n : Nat, n + 1 = 0 → False := nofun
theorem known_empty (l : List Nat) (h : l = []) : ∀ n ∈ l, n = 1 := by subst h; exact nofun
/-! A list with a member, and one of which nothing is known: refused, with the message of Lean's own `nofun`. -/
/--
error: Missing cases:
_, _
-/
#guard_msgs in
example : ∀ n ∈ [3], n = 1 := nofun
/--
error: Missing cases:
_, _
-/
#guard_msgs in
example (l : List Nat) : ∀ n ∈ l, n = 1 := nofun
/-! A list whose membership is another one: 0 is a member of the empty list here. Lean's own `nofun` and its message, not an error of the kernel. -/
@[instance_reducible] def odd : Membership Nat (List Nat) := ⟨fun l a => l = [] ∧ a = 0⟩
/--
error: Missing cases:
_, (And.intro Eq.refl Eq.refl)
-/
#guard_msgs in
example : ∀ a : Nat, @Membership.mem Nat (List Nat) odd [] a → a = 0 := nofun
end
/-! The same where the namespace is not open: Lean's own `nofun`, the same message. -/
/--
error: Missing cases:
_, (And.intro Eq.refl Eq.refl)
-/
#guard_msgs in
example : ∀ a : Nat, @Membership.mem Nat (List Nat) odd [] a → a = 0 := nofun
/-- info: 'CertiFFI.Card.Tests.JointClaim.NoMember.short' does not depend on any axioms -/
#guard_msgs in
#print axioms short
end CertiFFI.Card.Tests.JointClaim.NoMember
