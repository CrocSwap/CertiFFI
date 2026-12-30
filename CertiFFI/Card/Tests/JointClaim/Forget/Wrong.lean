/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Statement
/-! Why the header check refuses two wrong statements of `forget`: each time ONE part says no, and it is the wrong one. -/
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
namespace CertiFFI.Card.Tests.Forget.Wrong
set_option autoImplicit false
abbrev L : ListArg := CertiFFI.Card.Tests.Forget.items
abbrev B : List Block := [CertiFFI.Card.Tests.Forget.ends]
/-- `found` at offset 8: the field itself is declared, but it is the link to the next item. With 0 or 16 the check says yes. -/
theorem link_is_no_key : Handed.Node.fits B 8 L = false ∧ L.node.parts.any (Part.isPointer 8) = true ∧ L.chain.link = 8 ∧ Handed.Node.fits B 16 L = true ∧ Handed.Node.fits B 0 L = true := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Items of 16 bytes: `data` at 16 lies outside. Without that field 16 bytes would do. -/
abbrev small (parts : List Part) : ListArg := { L with node := { L.node with size := 16, parts } }
theorem outside : partsSound 16 0 L.node.parts = false ∧ partsSound 24 0 L.node.parts = true ∧ ListArg.fine B (small L.node.parts) = false ∧ ListArg.fine B (small (L.node.parts.take 2)) = true := ⟨rfl, rfl, rfl, rfl⟩
end CertiFFI.Card.Tests.Forget.Wrong
#print axioms CertiFFI.Card.Tests.Forget.Wrong.link_is_no_key
#print axioms CertiFFI.Card.Tests.Forget.Wrong.outside
