/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Adds.Proof
noncomputable section
namespace CertiFFI.Card.Tests.Adds.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
/-! A description and a value that must NOT go through. `check` has refused each of them, too, with the finished proof. -/
/-- The same function, but the array is said to be only filled. -/
def fillsSays : Described := { addSays with arrays := [⟨1, .reg 0, .reg 1, .fill⟩], allowed := fun _ _ => True }
def fillsModel (c : Seen []) (m : Held [] fillsSays.arrays [] false []) : Gives .void none [] fillsSays.arrays [] := ⟨(), (), ⟨(), (added m.arrays.1 (c.x 2), ()), (), (), (), ()⟩, []⟩
def one (x : BitVec (1 * 8)) : Held [] fillsSays.arrays [] false [] := ⟨(), ([x], ()), (), (), (), (), ()⟩
/-- `.fill` says nothing about the old contents, so a model that uses them is not `Fair`: [0] and [1] have the same length, and the results differ. -/
theorem needs_update : ¬ (Says.described fillsSays).Fair (exactly fillsModel) := by
  intro fair
  let c : Seen [] := ⟨fun _ => 0#64, (), []⟩
  have same := (fair.2.2 c c (one 0) (one 1) ⟨fun _ _ => rfl, fun _ _ => by split <;> trivial, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ rfl trivial ⟨rfl, trivial⟩ rfl rfl rfl).1
  have eq : fillsModel c (one 0) = fillsModel c (one 1) := by
    have h := congrFun same (fillsModel c (one 0))
    exact h.mp rfl
  have rows : added [0] 0#64 = added [1] 0#64 := congrArg (fun g => g.left.arrays.1) eq
  exact absurd rows (by decide)
/-- The sum as if the cleared bytes had held ones. -/
def sumWrong (n : Nat) (first : Nat) : Nat := if n = 0 ∨ 8 < n then 0 else (first + 1) % 256 + (first + (n - 1) + 1) % 256
theorem sum_differs : sum 3 7 = 16 ∧ sumWrong 3 7 = 18 := by decide
end CertiFFI.Card.Tests.Adds.Wrong
end
