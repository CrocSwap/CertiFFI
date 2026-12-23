/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LocalArray

/-! A counted fill writes one full word per iteration. Its pure value is
the list of store operands in execution order. The live prefix supplies
the read, so no value is assumed for an unwritten slot. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.LocalArray
open CertiFFI.Card.Walk (Bytes)
open Saved (Word Spill)
set_option autoImplicit false

def prefixValues (f : Nat → Word) (k : Nat) := (List.range k).map f

variable {f : Nat → Word} {i k : Nat}

theorem prefixLength (f : Nat → Word) (k : Nat) : (prefixValues f k).length = k := by
  simp only [prefixValues, List.length_map, List.length_range]

theorem prefixNext (f : Nat → Word) (k : Nat) :
    prefixValues f (k + 1) = prefixValues f k ++ [f k] := by
  rw [prefixValues, List.range_succ, List.map_append]
  rfl

theorem prefixGet (h : i < (prefixValues f k).length) :
    (prefixValues f k)[i] = f i := by
  simp only [prefixValues, List.getElem_map, List.getElem_range]

theorem prefixLookup (h : i < k) :
    (prefixValues f k)[i]? = some (f i) := by
  rw [List.getElem?_eq_getElem (by rw [prefixLength]; exact h), prefixGet]

theorem prefixMiss (h : k ≤ i) :
    (prefixValues f k)[i]? = none := by
  apply List.getElem?_eq_none
  rw [prefixLength]
  exact h

theorem maskedIndex (x m : Word) (h : m.toNat < k) :
    (x &&& m).toNat < k := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right h

/-- Close pure readback goals using the initialized length or a literal mask. -/
macro "local_array_value" : tactic =>
  `(tactic| solve
    | simp (disch := first | assumption | apply maskedIndex; decide | decide) only
        [prefixLength, prefixGet, prefixLookup, prefixMiss,
         BitVec.ofNat_toNat, BitVec.setWidth_eq]
    | apply maskedIndex; decide
    | assumption)

variable {V : Bytes} {sp x : Word} {depth back cap : Nat}

theorem Live.pushPrefix (h : Live V sp depth back cap (prefixValues f k))
    (room : k < cap) (stored : x = f k) :
    Live (Walk.patch V (slot sp back k) 8 (fun j => x.extractLsb' (8*j) 8))
      sp depth back cap (prefixValues f (k+1)) := by
  have next := h.pushPatch (by rw [prefixLength]; exact room) x
  rw [prefixLength] at next
  rw [prefixNext, ← stored]
  exact next

theorem Live.readPrefix (h : Live V sp depth back cap (prefixValues f k))
    (r : Word) (hi : r.toNat < k) :
    Spill V (base sp back + (r <<< (3 : Nat))) 8 (f r.toNat) := by
  have read := h.atIndex r (by rw [prefixLength]; exact hi)
  rw [prefixGet] at read
  exact read

end CertiFFI.Card.Entry.CallSafety.LocalArray
end
