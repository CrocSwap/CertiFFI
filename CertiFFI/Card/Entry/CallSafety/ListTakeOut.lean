/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.ListWords
/-! Taking one node out of a list with links in both directions: if the list was in order, it is in order again without this node (`InOrder.takeOut`). -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
set_option autoImplicit false
variable {at_ next prev : Nat → BitVec 64}
/-- `xs`: the nodes before the one that goes, `ys`: those behind it. The node before it now leads to the one behind it. -/
def nextWithout (next : Nat → BitVec 64) (xs : List Nat) (k j : Nat) : BitVec 64 := if xs.getLast? = some j then next k else next j
/-- And the one behind it points back to the one before it. -/
def prevWithout (prev : Nat → BitVec 64) (k : Nat) (ys : List Nat) (j : Nat) : BitVec 64 := if ys.head? = some j then prev k else prev j
/-- The first pointer changes only if the first node goes, the last one only if the last node goes. -/
def firstWithout (next : Nat → BitVec 64) (xs : List Nat) (k : Nat) (first : BitVec 64) : BitVec 64 := if xs = [] then next k else first
def lastWithout (prev : Nat → BitVec 64) (k : Nat) (ys : List Nat) (last : BitVec 64) : BitVec 64 := if ys = [] then prev k else last

theorem Stands.congr {next' prev' : Nat → BitVec 64} : ∀ {ks : List Nat} {p b : BitVec 64}, Stands at_ next prev p b ks → (∀ j ∈ ks, next' j = next j ∧ prev' j = prev j) → Stands at_ next' prev' p b ks
  | [], _, _, h, _ => h
  | k :: ks, _, _, ⟨a, b, c, d⟩, e => ⟨a, b, (e k List.mem_cons_self).2.trans c, by rw [(e k List.mem_cons_self).1]; exact Stands.congr d fun j m => e j (List.mem_cons_of_mem _ m)⟩
/-- The node behind `xs` points back to the last of `xs`, or to `b` if there is none. -/
theorem Stands.back_of {k : Nat} {ys : List Nat} : ∀ {xs : List Nat} {p b : BitVec 64}, Stands at_ next prev p b (xs ++ k :: ys) → prev k = (xs.getLast?.map at_).getD b
  | [], _, _, h => h.2.2.1
  | x :: xs, _, _, h => by
    rw [Stands.back_of h.2.2.2, List.getLast?_cons]
    cases xs.getLast? <;> rfl
/-- **Taking a node out.** All others stand in their old order, forwards and backwards. -/
theorem Stands.takeOut {k : Nat} {ys : List Nat} : ∀ {xs : List Nat} {p b : BitVec 64}, Stands at_ next prev p b (xs ++ k :: ys) → (xs ++ k :: ys).Nodup →
    Stands at_ (nextWithout next xs k) (prevWithout prev k ys) (firstWithout next xs k p) b (xs ++ ys)
  | [], p, b, ⟨_, _, c, d⟩, once => by
    have once' : ys.Nodup := (List.nodup_cons.mp once).2
    show Stands at_ _ _ (next k) b ys
    cases ys with
    | nil => exact d
    | cons y more =>
      obtain ⟨d1, d2, _, d4⟩ := d
      refine ⟨d1, d2, by simp [prevWithout, c], ?_⟩
      have : nextWithout next [] k y = next y := by simp [nextWithout]
      rw [this]
      refine d4.congr fun j m => ⟨by simp [nextWithout], ?_⟩
      have : y ≠ j := fun e => (List.nodup_cons.mp once').1 (e ▸ m)
      simp [prevWithout, this]
  | x :: xs, p, b, ⟨a, a', c, d⟩, once => by
    have split := List.nodup_cons.mp once
    have rest := Stands.takeOut d split.2
    have back : prevWithout prev k ys x = prev x := by
      have : ys.head? ≠ some x := fun e => split.1 (by simp [List.mem_of_head? e])
      simp [prevWithout, this]
    show Stands at_ _ _ (firstWithout next (x :: xs) k p) b (x :: (xs ++ ys))
    refine ⟨by simpa [firstWithout] using a, by simpa [firstWithout] using a', back.trans c, ?_⟩
    cases xs with
    | nil =>
      have now : nextWithout next [x] k x = next k := by simp [nextWithout]
      rw [now]
      refine Stands.congr rest fun j m => ⟨?_, rfl⟩
      have : x ≠ j := fun e => split.1 (by subst e; exact List.mem_append_right _ (List.mem_cons_of_mem _ (by simpa using m)))
      simp [nextWithout, this]
    | cons z more =>
      have same : nextWithout next (x :: z :: more) k = nextWithout next (z :: more) k := by funext j; simp [nextWithout, List.getLast?_cons_cons]
      have now : nextWithout next (z :: more) k x = next x := by
        have : (z :: more).getLast? ≠ some x := fun e => split.1 (List.mem_append_left _ (List.mem_of_getLast? e))
        simp [nextWithout, this]
      rw [same, now]
      simpa [firstWithout] using rest
/-- And the pointer to the last node is right again. -/
theorem lastOf_takeOut {k : Nat} {xs ys : List Nat} {p last : BitVec 64} (h : Stands at_ next prev p 0 (xs ++ k :: ys)) (right : last = lastOf at_ (xs ++ k :: ys)) : lastWithout prev k ys last = lastOf at_ (xs ++ ys) := by
  unfold lastWithout
  cases ys with
  | nil => rw [ite_eq_left rfl, h.back_of]; simp [lastOf]
  | cons y more => rw [ite_eq_right (by simp), right]; simp [lastOf, List.getLast?_append, List.getLast?_cons]
/-- Around position `k` the positions of `n` nodes fall into those before, `k`, and those behind; without `k` they are `without n k`. -/
theorem range_around {n k : Nat} (h : k < n) : List.range n = List.range k ++ k :: (List.range' (k + 1) (n - k - 1)) ∧ without n k = List.range k ++ List.range' (k + 1) (n - k - 1) := by
  have e : List.range n = List.range k ++ k :: (List.range' (k + 1) (n - k - 1)) := by
    have two : List.range' 0 k ++ List.range' (0 + k) (n - k - 1 + 1) = List.range' 0 (k + (n - k - 1 + 1)) := by first | exact List.range'_append_1 | exact List.range'_append_1 _ _ _
    rw [Nat.zero_add] at two
    calc List.range n = List.range' 0 n := List.range_eq_range'
      _ = List.range' 0 (k + (n - k - 1 + 1)) := congrArg (fun j => List.range' 0 j) (show n = k + (n - k - 1 + 1) by omega)
      _ = List.range' 0 k ++ List.range' k (n - k - 1 + 1) := two.symm
      _ = _ := by rw [List.range_eq_range', List.range'_succ]
  refine ⟨e, ?_⟩
  unfold without
  rw [e, List.filter_append, List.filter_cons]
  have a : (List.range k).filter (· != k) = List.range k := List.filter_eq_self.mpr fun j m => by have := List.mem_range.mp m; simp; omega
  have b : (List.range' (k + 1) (n - k - 1)).filter (· != k) = List.range' (k + 1) (n - k - 1) := List.filter_eq_self.mpr fun j m => by have := List.mem_range'_1.mp m; simp; omega
  simp [a, b]
/-- **In the words of the page:** a list in order at the call is in order again without node `k`. -/
theorem InOrder.takeOut {first last : BitVec 64} {n k : Nat} (h : InOrder at_ next prev first last n) (inside : k < n) :
    let ys := List.range' (k + 1) (n - k - 1)
    Stands at_ (nextWithout next (List.range k) k) (prevWithout prev k ys) (firstWithout next (List.range k) k first) 0 (without n k) ∧ lastWithout prev k ys last = lastOf at_ (without n k) := by
  obtain ⟨e, w⟩ := range_around inside
  have once : (List.range n).Nodup := List.nodup_range
  unfold InOrder at h
  rw [e] at h once
  rw [w]
  exact ⟨h.1.takeOut once, lastOf_takeOut h.1 h.2⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
end
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed.InOrder.takeOut
