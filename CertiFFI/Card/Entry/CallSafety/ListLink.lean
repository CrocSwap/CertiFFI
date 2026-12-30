/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ListMemory
@[expose] public noncomputable section
/-! A write ONTO the link of a node. `Piece.store` (ListMemory.lean) asks that the write misses the link; this file is for the write that turns it: taking a node out, or putting one in.
The chain up to the node stays, its last pointer is the new number, and behind it stands whatever chain begins there.
`Cells.store` says the same without a chain, for nodes that keep their places while the links between them change.
Not here: taking out the FIRST node. That writes the pointer to the list, which is no link of a node. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim (memory)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked
variable {n : Node} {V U : Bytes} {p q r d : Ptr} {ps qs : List Ptr} {x y : n.Val} {xs ys : List n.Val} {i j o w : Nat}

/-- The word at the link of a node, read back from memory. -/
theorem next_of_view {a : Ptr} (new : wordView U (n.base a + BitVec.ofNat 64 (n.back + n.link)) 8 d) : n.next U a = d := by
  unfold Node.next
  rw [Node.slot_eq]
  exact number_of_view new

/-- **A write onto the link of node `i`.** `rest`: the chain that begins at the written address `d`; the write touches none of its nodes. Before the write it may be a part of the same list or not.
Taking the next node out: `rest` is what stands behind it. Putting one in: `rest` is the new node and what stood behind `i`. -/
theorem Piece.turn (h : Piece V n q p ps xs) (hi : i < xs.length) (ok : Fits n)
    (sep : ∀ k < i, Apart (n.base (cursor ps q i) + BitVec.ofNat 64 (n.back + n.link)) 8 (n.base (cursor ps q k)) n.b.size)
    (up : Updated (n.back + n.link) 8 d n.b.parts xs[i] y) (valid : Valid n.b.parts y)
    (eff : Effect V U (n.base (cursor ps q i) + BitVec.ofNat 64 (n.back + n.link)) 8)
    (new : wordView U (n.base (cursor ps q i) + BitVec.ofNat 64 (n.back + n.link)) 8 d)
    (rest : Piece V n r d qs ys)
    (away : ∀ t ∈ qs, Apart (n.base (cursor ps q i) + BitVec.ofNat 64 (n.back + n.link)) 8 (n.base t) n.b.size) :
    Piece U n r p (ps.take (i + 1) ++ qs) ((xs.set i y).take (i + 1) ++ ys) := by
  have len := h.length
  have front : Piece U n d p (ps.take (i + 1)) ((xs.set i y).take (i + 1)) := by
    have same : ∀ k ≤ i, cursor (ps.take (i + 1)) d k = cursor ps q k := by
      intro k le
      have a : k < ps.length := by omega
      simp [cursor, List.getElem?_take, Nat.lt_succ_of_le le, List.getElem?_eq_getElem a]
    refine Piece.of_get (by simp [len]) ((same 0 (Nat.zero_le _)).trans h.head) ?_
    intro k hk
    have hk' : k < i + 1 ∧ k < xs.length := by simpa [Nat.lt_min] using hk
    obtain ⟨old, e⟩ := h.get hk'.2
    rw [same k (Nat.le_of_lt_succ hk'.1), List.getElem_take]
    by_cases eq : i = k
    · subst k
      rw [List.getElem_set_self]
      refine ⟨old.store ok.inside ok.link up valid eff new, (next_of_view new).trans ?_⟩
      have out : (ps.take (i + 1))[i + 1]? = none := List.getElem?_eq_none (by simp; omega)
      simp [cursor, out]
    · rw [List.getElem_set_ne eq]
      obtain ⟨c, v⟩ := old.carry ok (eff.keep (sep k (by omega)))
      exact ⟨c, (v.trans e).trans (same (k + 1) (by omega)).symm⟩
  exact front.append (rest.away ok eff away)

/-- **Taking out the nodes between `i` and `j`,** `j` itself stays; with `j = i + 2` it is the one node behind `i`. `d` is the address of node `j`, or the end. -/
theorem Piece.takeOut (h : Piece V n q p ps xs) (hi : i < xs.length) (hj : i < j) (ok : Fits n)
    (sep : Clear n ps q i (n.back + n.link) 8)
    (up : Updated (n.back + n.link) 8 (cursor ps q j) n.b.parts xs[i] y) (valid : Valid n.b.parts y)
    (eff : Effect V U (n.base (cursor ps q i) + BitVec.ofNat 64 (n.back + n.link)) 8)
    (new : wordView U (n.base (cursor ps q i) + BitVec.ofNat 64 (n.back + n.link)) 8 (cursor ps q j)) :
    Piece U n q p (ps.take (i + 1) ++ ps.drop j) ((xs.set i y).take (i + 1) ++ xs.drop j) := by
  have len := h.length
  obtain ⟨m, _, tail⟩ := h.cut j
  have here : cursor ps q j = m := by
    have e := tail.head
    simpa [cursor, List.getElem?_drop] using e
  refine h.turn hi ok (fun k lt => sep k (by omega) (by omega)) up valid eff new (here ▸ tail) ?_
  intro t mem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem mem
  have hk' : j + k < ps.length := by simp at hk; omega
  have s := sep (j + k) hk' (by omega)
  rw [show cursor ps q (j + k) = ps[j + k] by simp [cursor, List.getElem?_eq_getElem hk']] at s
  rwa [List.getElem_drop]

/-- **Nodes by their places, without a chain:** a write into node `i`, onto the link or not, gives node `i` its new contents and leaves every other node as it is. `at_`: where the nodes stand, for example at entry. -/
theorem Cells.store {at_ : Nat → Ptr} (cells : ∀ k (hk : k < xs.length), Cell V n (at_ k) xs[k]) (hi : i < xs.length) (ok : Fits n) (fit : o + w ≤ n.b.size)
    (sep : ∀ k < xs.length, i ≠ k → Apart (n.base (at_ i) + BitVec.ofNat 64 o) w (n.base (at_ k)) n.b.size)
    {d : BitVec (w * 8)} (up : Updated o w d n.b.parts xs[i] y) (valid : Valid n.b.parts y)
    (eff : Effect V U (n.base (at_ i) + BitVec.ofNat 64 o) w) (new : wordView U (n.base (at_ i) + BitVec.ofNat 64 o) w d) :
    ∀ k (hk : k < (xs.set i y).length), Cell U n (at_ k) (xs.set i y)[k] := by
  intro k hk
  have hk' : k < xs.length := by simpa using hk
  by_cases eq : i = k
  · subst k
    rw [List.getElem_set_self]
    exact (cells i hi).store ok.inside fit up valid eff new
  · rw [List.getElem_set_ne eq]
    exact ((cells k hk').carry ok (eff.keep (sep k hk' eq))).1
end CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked
end
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked.Piece.turn
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked.Piece.takeOut
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked.Cells.store
