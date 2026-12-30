/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! An argument in `coded` that begins right behind a struct: a list whose head the function writes, while the entries behind the head are only read. The header check takes it, and refuses it with another distance, behind a struct that may be NULL, and behind nothing. -/
namespace CertiFFI.Card.Tests.JointClaim.CodedBehind
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
/-- The head of a list: 4 bytes that say how long it is, 2 bytes for the number of its entries. -/
def head : Block := ⟨.reg 0, 6, 1, [⟨0, 4, 1, []⟩, ⟨4, 2, 1, []⟩], .update, false, false⟩
def entries (distance : Nat) : CodedArg := ⟨.after (.reg 0) distance, fun _ => none⟩
theorem right : codedSound true [head] [] [] [entries 6] = true := by decide
/-- WRONG: the distance is not the size of the struct. With 5 the two would share a byte; with 8 there would be 2 bytes of which nothing is said. -/
theorem other_distance : codedSound true [head] [] [] [entries 5] = false ∧ codedSound true [head] [] [] [entries 8] = false := by decide
/-- WRONG: the struct may be NULL. -/
theorem may_be_null : codedSound true [{ head with null := true }] [] [] [entries 6] = false := by decide
/-- WRONG: no struct stands there. -/
theorem no_struct : codedSound true [] [] [] [entries 6] = false ∧ codedSound true [{ head with place := .reg 1 }] [] [] [entries 6] = false := by decide
/-- WRONG: the same place twice, and a place in front of a struct. -/
theorem others : codedSound true [head] [] [] [entries 6, entries 6] = false ∧ codedSound true [head] [] [] [⟨.before (.reg 0) 6, fun _ => none⟩] = false := by decide
/-- WRONG: the register of the struct is given as a number as well. -/
theorem register_twice : (∀ w : RegBits, w.reg = 0 → codedSound true [head] [] [w] [entries 6] = false) := by
  intro w h; cases w; cases h; rfl
/-- WRONG for a described function: there the bytes begin only where a pointer may stand. -/
theorem described : codedSound false [head] [] [] [entries 6] = false := by decide
end CertiFFI.Card.Tests.JointClaim.CodedBehind
