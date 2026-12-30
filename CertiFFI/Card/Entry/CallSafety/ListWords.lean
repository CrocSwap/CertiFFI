/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! Words about lists linked in both directions, for `allowed` and `value` of a joint claim, on top of WorksLists.lean: the list is in order at the call (`InOrder`), and which list there is afterwards (`Stands`). -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
/-- Where node `i` stands: at the first pointer, or at the link of the node before it. `links`: the links as they stand in the described contents. -/
def nodeAt (first : BitVec 64) (links : List (BitVec 64)) : Nat → BitVec 64 | 0 => first | i + 1 => links.getD i 0
/-- THE LIST AFTERWARDS. From `p` one comes to exactly the old nodes `ks`, in this order, and then to 0; each points back to the one before it, the first to 0. `at_`: where the nodes stand; `next`, `prev`: their links afterwards. -/
def Stands (at_ next prev : Nat → BitVec 64) : (p before : BitVec 64) → List Nat → Prop
  | p, _, [] => p = 0
  | p, before, k :: ks => p ≠ 0 ∧ p = at_ k ∧ prev k = before ∧ Stands at_ next prev (next k) (at_ k) ks
/-- The pointer to the last node: 0 for an empty list. -/
def lastOf (at_ : Nat → BitVec 64) (ks : List Nat) : BitVec 64 := (ks.getLast?.map at_).getD 0
/-- All positions but one, in the old order. -/
def without (n k : Nat) : List Nat := (List.range n).filter (· != k)
/-- `nodeAt` is the truth: if the links told are those in memory, it is the address of node `i` in the words of the claim. -/
theorem nodeAt_eq (c : Chain) (s : State) (n : Nat) (ends : c.Ends s n) (links : List (BitVec 64)) (long : links.length = n)
    (told : ∀ i (h : i < links.length), links[i] = number (memory s) ((c.place i).address s + BitVec.ofNat 64 c.link) 8) (i : Nat) (h : i < n) : nodeAt (c.start.address s) links i = (c.place i).address s := by
  cases i with
  | zero => rfl
  | succ j =>
    have a : j < links.length := by omega
    have there := ends.1 j (by omega)
    show links.getD j 0 = if (c.place j).address s = 0 then 0 else _
    rw [ite_eq_right there, ← told j a]; simp [List.getD, a]
/-- WHAT `allowed` MUST SAY OF THE LIST AT THE CALL: the premise of the claim follows only `next`. Here: each of the `n` nodes points back to the one before it, and the pointer to the last node is right. -/
def InOrder (at_ next prev : Nat → BitVec 64) (first last : BitVec 64) (n : Nat) : Prop := Stands at_ next prev first 0 (List.range n) ∧ last = lastOf at_ (List.range n)
/-- The first node whose field equals `x`; `values`: that field of every node. -/
def firstWith (values : List (BitVec 64)) (x : BitVec 64) : Option Nat := values.findIdx? (· == x)
/-- AN ENTRY OF ITS OWN for blocks handed over: the first node whose field equals `x`. If no node fits, NO block, not one at address 0. -/
def handedNode (first : BitVec 64) (links values : List (BitVec 64)) (x : BitVec 64) (size : Nat) : List (BitVec 64 × Nat) := match firstWith values x with | some k => [(nodeAt first links k, size)] | none => []
/-- The two theorems, found and not found, together cover every list. -/
theorem found_or_not (values : List (BitVec 64)) (x : BitVec 64) : (∃ k, k < values.length ∧ firstWith values x = some k ∧ values[k]? = some x) ∨ (firstWith values x = none ∧ x ∉ values) := by
  cases h : firstWith values x with
  | none => right; refine ⟨rfl, fun m => ?_⟩; have := List.findIdx?_eq_none_iff.mp h x m; simp at this
  | some k => left; obtain ⟨a, b, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h; exact ⟨k, a, rfl, by rw [List.getElem?_eq_getElem a]; simpa using b⟩
/-- In the memory `V` one comes from `p` over exactly the addresses `l`, by the link at `link`, to 0; and each node points back, by its field at `back`. -/
def WalksOver (V : Bytes) (link back : Nat) : (p before : BitVec 64) → List (BitVec 64) → Prop
  | p, _, [] => p = 0
  | p, before, a :: l => p ≠ 0 ∧ p = a ∧ number V (a + BitVec.ofNat 64 back) 8 = before ∧ WalksOver V link back (number V (a + BitVec.ofNat 64 link) 8) a l
/-- FROM THE AUTHOR'S NUMBERS TO THE MEMORY AFTERWARDS: if the fields of the nodes `ks` stand in `V` as the model says (that is `ListAfter`), then `Stands` is true of `V` itself. Of a node that is not in `ks` nothing is needed. -/
theorem Stands.inMemory {at_ next prev : Nat → BitVec 64} {V : Bytes} {link back : Nat} : ∀ {ks : List Nat} {p before : BitVec 64}, Stands at_ next prev p before ks →
    (∀ k ∈ ks, number V (at_ k + BitVec.ofNat 64 link) 8 = next k ∧ number V (at_ k + BitVec.ofNat 64 back) 8 = prev k) → WalksOver V link back p before (ks.map at_)
  | [], _, _, h, _ => h
  | k :: ks, _, _, ⟨a, b, c, d⟩, h => ⟨a, b, ((h k (by simp)).2.trans c), by rw [(h k (by simp)).1]; exact Stands.inMemory d fun j m => h j (by simp [m])⟩
example : handedNode 0x100 [0x200, 0x300, 0] [7, 8, 8] 8 24 = [(0x200, 24)] := by decide
example : handedNode 0x100 [0x200, 0x300, 0] [7, 8, 8] 9 24 = [] := by decide
/-- Wrong at the call: node 2 points back to itself. -/
example : ¬ InOrder (nodeAt 0x100 [0x200, 0x300, 0]) ([0x200, 0x300, 0].getD · 0) ([0, 0x100, 0x300].getD · 0) 0x100 0x300 3 := by
  rintro ⟨⟨-, -, -, -, -, -, -, -, h, -⟩, -⟩; exact absurd h (by decide)
example : without 4 1 = [0, 2, 3] := by decide
/-- Three nodes at 0x100, 0x200, 0x300; the middle one is taken out. -/
example : Stands (nodeAt 0x100 [0x200, 0x300, 0]) ([0x300, 0x300, 0].getD · 0) ([0, 0x100, 0x100].getD · 0) 0x100 0 (without 3 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
/-- Wrong: the pointer back was forgotten. -/
example : ¬ Stands (nodeAt 0x100 [0x200, 0x300, 0]) ([0x300, 0x300, 0].getD · 0) ([0, 0x100, 0x200].getD · 0) 0x100 0 (without 3 1) := by
  rintro ⟨-, -, -, -, -, h, -⟩; exact absurd h (by decide)
end CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
end
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed.nodeAt_eq
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed.found_or_not
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed.Stands.inMemory
