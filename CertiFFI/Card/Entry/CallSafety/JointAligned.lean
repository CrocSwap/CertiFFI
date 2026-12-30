/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim

/-! What the field `aligned` of the joint claim says about loads and stores that the header names (`alignedBoth`). -/
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk
set_option autoImplicit false

/-- Both lists empty: the field is the one of the claim without them. -/
theorem empty_as_before (coded : List CodedArg) (arrays : List ArrayArg) (f : Code) (reaches : List Code) : alignedBoth [] [] coded arrays f reaches = alignedIn coded arrays f reaches := rfl
/-- Nobody is forgotten, whatever `coded` says: an instruction that does not state its alignment stands in one of the lists. -/
theorem all_named {ls ss : List (Nat × Nat)} {coded : List CodedArg} {arrays : List ArrayArg} {f : Code} {reaches : List Code} (some_ : (ls.isEmpty && ss.isEmpty) = false)
    (ok : alignedBoth ls ss coded arrays f reaches = true) {k i : Nat} {g : Code} (at_ : (f :: reaches)[k]? = some g) (hi : i < g.text.count) (states : g.width i ≠ align (g.text.op i)) :
    (k, i) ∈ ls ∨ (k, i) ∈ ss := by
  rw [alignedBoth, some_] at ok
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at ok
  have here := List.all_eq_true.mp ok.2 k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1)
  rw [at_] at here
  have row := List.all_eq_true.mp here i (List.mem_range.mpr hi)
  rcases Bool.or_eq_true_iff.mp row with a | b
  · rcases Bool.or_eq_true_iff.mp a with a | b
    · exact absurd (beq_iff_eq.mp a) states
    · exact .inl (List.contains_iff_mem.mp b)
  · exact .inr (List.contains_iff_mem.mp b)
/-- Nothing too much: each entry is of the kind of its list. -/
theorem each_is {ls ss : List (Nat × Nat)} {coded : List CodedArg} {arrays : List ArrayArg} {f : Code} {reaches : List Code} (some_ : (ls.isEmpty && ss.isEmpty) = false)
    (ok : alignedBoth ls ss coded arrays f reaches = true) : (∀ q ∈ ls, statesOne unalignedLoad (f :: reaches) q = true) ∧ ∀ q ∈ ss, statesOne unalignedStore (f :: reaches) q = true := by
  rw [alignedBoth, some_] at ok
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at ok
  exact ⟨List.all_eq_true.mp ok.1.1.2, List.all_eq_true.mp ok.1.2⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
