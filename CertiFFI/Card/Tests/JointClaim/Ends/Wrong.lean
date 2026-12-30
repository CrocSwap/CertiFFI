/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Ends.Proof
noncomputable section
namespace CertiFFI.Card.Tests.Ends.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
/-! Two descriptions and one value that must NOT go through. `check` has refused each of them, too, with the finished proof. -/
/-- Two arrays at the same register, one filled and one read. -/
def twiceSays : Described := { fillSays with arrays := [⟨1, .reg 0, .reg 1, .fill⟩, ⟨1, .reg 0, .reg 1, .read⟩], allowed := fun _ _ => True }
theorem twice : ({ header with assumed := [{ fill with says := .described twiceSays }] } : Header).sound 160 = false := by decide +kernel
/-- The sum one too big. -/
def sumWrong (n : Nat) (first : Nat) : Nat := if n = 0 ∨ 64 < n then 0 else first % 256 + (first + n) % 256
theorem sum_differs : sum 3 7 = 16 ∧ sumWrong 3 7 = 17 := by decide
end CertiFFI.Card.Tests.Ends.Wrong
end
