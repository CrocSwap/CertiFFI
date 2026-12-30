/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.ListMemory
import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
import CertiFFI.Card.Entry.CallSafety.ListWords
/-! Rules for a proof about a function with lists in its header: a load from a node, the end of the loop, two nodes are apart, and the search that finds the node handed over (`Handed.Node`). -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim (memory)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false
variable {l : ListArg} {E : Env} {s : State} {ns : List (Contents l.node.parts)} {i j : Nat}
/-- The claim's list is the list of ListMemory.lean; all rules there can be used. -/
theorem given_listAt (g : ListGiven l E s ns) (use : l.node.use = .read ∨ l.node.use = .update) :
    Linked.ListAt (memory s) (Linked.layout l.chain l.node) (l.chain.start.address s) (Linked.addresses l.chain s ns.length) ns := Linked.fromCall g.ends g.each use
/-- The link of node `i` holds the address of the next one, or 0 behind the last. -/
theorem given_next (g : ListGiven l E s ns) (h : i < ns.length) : number (memory s) ((l.chain.place i).address s + BitVec.ofNat 64 l.chain.link) 8 = (l.chain.place (i + 1)).address s :=
  (ite_eq_right (g.ends.1 i h)).symm
/-- At node `i` the loop goes on exactly if `i` is not the end. -/
theorem given_there (g : ListGiven l E s ns) (h : i ≤ ns.length) : (l.chain.place i).address s ≠ 0 ↔ i < ns.length := by
  constructor
  · intro there
    rcases Nat.eq_or_lt_of_le h with e | lt
    · subst e; exact absurd g.ends.2 there
    · exact lt
  · exact g.ends.1 i
/-- Two nodes never stand at the same place. -/
theorem given_apart (g : ListGiven l E s ns) (use : l.node.use = .read ∨ l.node.use = .update) (lt : i < j) (le : j ≤ ns.length) : (l.chain.place i).address s ≠ (l.chain.place j).address s := by
  have d := (given_listAt g use).distinct lt le
  rwa [Linked.cursor_eq g.ends (Nat.le_trans (Nat.le_of_lt lt) le), Linked.cursor_eq g.ends le] at d
/-- A load of a declared field of node `i`: allowed, and it gives the described number. -/
theorem given_load (g : ListGiven l E s ns) (use : l.node.use = .read ∨ l.node.use = .update) (h : i < ns.length) {o w al : Nat} {d : BitVec (w * 8)} (field : Linked.Field l.node.parts ns[i] o w d)
    {all : List Area} {wr : Bool} (mem : (⟨wr, (l.at i).base s, l.node.size⟩ : Area) ∈ all) (fit : o + w ≤ l.node.size) (unit : l.node.align % al = 0) (lane : o % al = 0) :
    SpanAt (InAreas all) ((l.at i).base s + BitVec.ofNat 64 o) w al ∧ ReadOK s (memory s) ((l.at i).base s + BitVec.ofNat 64 o) w d :=
  Linked.Piece.read (given_listAt g use) h field (g.each i h) use (Linked.atNode g.ends h) mem fit unit lane
end CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed

namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint.Handed.Node
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
/-- The number that the search compares at node `i`. -/
def keyAt (s : State) (l : ListArg) (field i : Nat) : BitVec 64 := number (memory s) ((l.chain.place i).address s + BitVec.ofNat 64 field) 8
/-- THE SEARCH, for the loop's invariant "no node before `i` fits": the loop stops at the first that fits, and exactly this node is handed over. -/
theorem searchNow_found {s : State} {l : ListArg} {field : Nat} {x : BitVec 64} : ∀ {n j i : Nat}, i < n → (∀ m < i, keyAt s l field (j + m) ≠ x) → keyAt s l field (j + i) = x →
    searchNow s l field x j n = [((l.chain.place (j + i)).address s, l.node.size)]
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, 0, _, _, hit => ite_eq_left hit
  | n + 1, j, i + 1, h, before, hit => by
    have first : keyAt s l field j ≠ x := before 0 (Nat.succ_pos _)
    have rest := searchNow_found (n := n) (j := j + 1) (i := i) (Nat.lt_of_succ_lt_succ h)
      (fun m a => by have := before (m + 1) (Nat.succ_lt_succ a); rwa [show j + (m + 1) = j + 1 + m by omega] at this) (by rwa [show j + (i + 1) = j + 1 + i by omega] at hit)
    rw [show j + (i + 1) = j + 1 + i by omega, ← rest]
    exact ite_eq_right first
/-- The loop came to the end: nothing is handed over. -/
theorem searchNow_none {s : State} {l : ListArg} {field : Nat} {x : BitVec 64} : ∀ {n j : Nat}, (∀ m < n, keyAt s l field (j + m) ≠ x) → searchNow s l field x j n = []
  | 0, _, _ => rfl
  | n + 1, j, no => by
    have first : keyAt s l field j ≠ x := no 0 (Nat.succ_pos _)
    have rest := searchNow_none (n := n) (j := j + 1) fun m a => by have := no (m + 1) (Nat.succ_lt_succ a); rwa [show j + (m + 1) = j + 1 + m by omega] at this
    exact (ite_eq_right first).trans rest
end CertiFFI.Card.Entry.CallSafety.Claim.Joint.Handed.Node
end
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed.given_apart
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed.given_load
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.Handed.Node.searchNow_found
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.Handed.Node.searchNow_none
