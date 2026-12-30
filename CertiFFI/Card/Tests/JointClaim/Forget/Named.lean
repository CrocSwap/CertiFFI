/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Example
import CertiFFI.Card.Entry.CallSafety.ListOrder
/-! `forget` once more, with the condition "the list is in order" in the form that takes only numbers and places (ListOrder.lean). It says the same as the condition in Statement.lean, so the result is the same. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open Fields
set_option autoImplicit false
/-- List 0 of the header; the pointer back stands at 0 of each item; `last` at 8 of `struct list`. -/
abbrev order : ListOrder.Order := ⟨0, 0, .stored (.reg 0) 8⟩
theorem order_sound : ListOrder.sound H order = true := by rfl
/-- Refused: the place of the FIRST pointer in the place of the last one. -/
theorem Wrong.first_is_not_last : ListOrder.sound H ⟨0, 0, .stored (.reg 0) 0⟩ = false := by rfl
/-- Refused: the link itself as the pointer back. -/
theorem Wrong.link_is_not_back : ListOrder.sound H ⟨0, 8, .stored (.reg 0) 8⟩ = false := by rfl
/-- Refused: a list that the header doesn't have. -/
theorem Wrong.no_second_list : ListOrder.sound H ⟨1, 0, .stored (.reg 0) 8⟩ = false := by rfl
/-- `data` is not NULL, and the list is in order. -/
def allowedNamed (c : H.Seen) (m : H.Held) : Prop := c.x 1 ≠ 0 ∧ ListOrder.holds H order c m
theorem field (o : Nat) (get : Item → BitVec 64) (is : ∀ c : Item, fieldIn o items.node.parts c = some (get c)) (es : List Item) (i : Nat) : ListOrder.pointerOf o es i = (es[i]?.map get).getD 0 := by
  unfold ListOrder.pointerOf
  cases es[i]? with
  | none => rfl
  | some c => exact congrArg (·.getD 0) (is c)
theorem next_is (c : Item) : fieldIn 8 items.node.parts c = some c.next := by
  show some ((Item.next c).setWidth 64) = _
  rw [BitVec.setWidth_eq]
theorem prev_is (c : Item) : fieldIn 0 items.node.parts c = some c.prev := by
  show some ((Item.prev c).setWidth 64) = _
  rw [BitVec.setWidth_eq]
theorem same (c : H.Seen) (m : H.Held) : ListOrder.holds H order c m ↔ InOrder (at_ m) (nextOf (nodes m)) (prevOf (nodes m)) (firstOf m) (lastAt m) (nodes m).length := by
  have first : Handed.Node.numberAt H c.x m (.stored (.reg 0) 0) = firstOf m := by
    show ((firstOf m).setWidth 64) = _
    rw [BitVec.setWidth_eq]
  have last : Handed.Node.numberAt H c.x m (.stored (.reg 0) 8) = lastAt m := by
    show ((lastAt m).setWidth 64) = _
    rw [BitVec.setWidth_eq]
  have links : ((nodes m).map fun e => (fieldIn 8 items.node.parts e).getD 0) = (nodes m).map Item.next := List.map_congr_left fun e _ => by rw [next_is]; rfl
  show InOrder (nodeAt (Handed.Node.numberAt H c.x m (.stored (.reg 0) 0)) ((nodes m).map fun e => (fieldIn 8 items.node.parts e).getD 0)) (ListOrder.pointerOf 8 (nodes m)) (ListOrder.pointerOf 0 (nodes m)) (Handed.Node.numberAt H c.x m (.stored (.reg 0) 0)) (Handed.Node.numberAt H c.x m (.stored (.reg 0) 8)) (nodes m).length ↔ _
  rw [first, last, links, funext (field 8 Item.next next_is (nodes m)), funext (field 0 Item.prev prev_is (nodes m))]
  exact Iff.rfl
theorem allowed_same : (allowedNamed : H.Seen → H.Held → Prop) = allowed := funext fun c => funext fun m => propext (and_congr_right fun _ => same c m)
theorem Example.named : CertifiedJoint H (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] allowedNamed (fun _ _ => 4624) 4624 none (fun _ => value) handed := by
  rw [allowed_same]; exact result
theorem Example.showsNamed : ExampleShows H .fixed ((), ()) allowedNamed (fun _ _ => 4624) 4624 value handed (.node found) := by
  rw [allowed_same]; exact Example.shows
/-- The blocks handed over in the form that `check` reads: the entry is written out. It is the same function. -/
theorem handed_written : handedFrom H [.node ⟨0, 16, .reg 1⟩] = handed := funext fun _ => funext fun _ => List.append_nil _
/-- The certificate as `check` asks for it. -/
theorem Example.written : CertifiedJoint H (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] allowedNamed (fun _ _ => 4624) 4624 none (fun _ => value) (handedFrom H [.node ⟨0, 16, .reg 1⟩]) := by
  rw [handed_written]; exact Example.named
/-- One call in which a node is handed over: `check` asks for it, one for each entry that is no plain pointer. -/
theorem Example.hands_0 : ∃ _ : Unit, ExampleShows H .fixed ((), ()) allowedNamed (fun _ _ => 4624) 4624 value (handedFrom H [.node ⟨0, 16, .reg 1⟩]) (.node ⟨0, 16, .reg 1⟩) := by
  rw [handed_written]; exact ⟨(), Example.showsNamed⟩
end CertiFFI.Card.Tests.Forget
end
#print axioms CertiFFI.Card.Tests.Forget.Wrong.first_is_not_last
#print axioms CertiFFI.Card.Tests.Forget.Example.named
#print axioms CertiFFI.Card.Tests.Forget.Example.showsNamed
#print axioms CertiFFI.Card.Tests.Forget.Example.written
#print axioms CertiFFI.Card.Tests.Forget.Example.hands_0
