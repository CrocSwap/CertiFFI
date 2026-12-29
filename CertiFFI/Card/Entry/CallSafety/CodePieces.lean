/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan

/-! The words of a code and its rows, some at a time. For a long function `tools/open_door/listing.py` writes theorems about at
most 64 of them each, so that the kernel never holds all rows at once, and puts them together with the theorems of this file.
What comes out, `words_of_wordsIn` and `rowsOK_of_rowsIn`, says the same as one question about all of them. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Layout
open CertiFFI.Card.Walk
set_option autoImplicit false

private theorem range_add (s n m : Nat) : List.range' s (n + m) = List.range' s n ++ List.range' (s + n) m := by
  simp

/-- A question about each number, asked for some of them at a time. -/
theorem all_add {p : Nat → Bool} {s n m : Nat} (a : (List.range' s n).all p = true) (b : (List.range' (s + n) m).all p = true) :
    (List.range' s (n + m)).all p = true := by
  rw [range_add, List.all_append, a, b]; rfl

theorem all_of_pieces {p : Nat → Bool} {k c : Nat} (count : k = c) (a : (List.range' 0 c).all p = true) : (List.range k).all p = true := by
  rw [count, List.range_eq_range']; exact a

/-- `rowsOK` for the `n` rows from `s` on. -/
def rowsIn (t : Listing.Text) (w : Nat → Nat) (s n : Nat) : Bool :=
  (List.range' s n).all fun i => t.check i && decide (0 < w i)

/-- The `n` words from `s` on are these. -/
def wordsIn (t : Listing.Text) (s n : Nat) (l : List (BitVec 32)) : Prop :=
  (List.range' s n).map t.words = l

theorem rowsIn_add {t : Listing.Text} {w : Nat → Nat} {s n m : Nat} (a : rowsIn t w s n = true) (b : rowsIn t w (s + n) m = true) :
    rowsIn t w s (n + m) = true :=
  all_add a b

theorem rowsOK_of_rowsIn {t : Listing.Text} {w : Nat → Nat} {c : Nat} (count : t.count = c) (a : rowsIn t w 0 c = true) :
    rowsOK t w = true :=
  all_of_pieces count a

theorem wordsIn_add {t : Listing.Text} {s n m : Nat} {l k : List (BitVec 32)} (a : wordsIn t s n l) (b : wordsIn t (s + n) m k) :
    wordsIn t s (n + m) (l ++ k) := by
  unfold wordsIn at *
  rw [range_add, List.map_append, a, b]

theorem words_of_wordsIn {t : Listing.Text} {c : Nat} {l : List (BitVec 32)} (count : t.count = c) (a : wordsIn t 0 c l) :
    (List.range t.count).map t.words = l := by
  unfold wordsIn at a
  rw [count, List.range_eq_range']; exact a

end CertiFFI.Card.Entry.CallSafety.Layout
