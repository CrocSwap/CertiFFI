/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim

/-! A memory that holds a chosen byte at every address below a limit, and a table layout in it: every slot of the
layout holds its word, every other slot of a table holds zero. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinMemory
set_option autoImplicit false

/-- The memory with the byte `f a` at every `a < n`. -/
def full (f : Nat → BitVec 8) : Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => ∅
  | n + 1 => (full f n).insert n (f n)

theorem full_get (f : Nat → BitVec 8) (n a : Nat) : (full f n).get? a = if a < n then some (f a) else none := by
  induction n with
  | zero => simp [full]
  | succ n ih =>
    rw [Std.ExtHashMap.get?_eq_getElem?] at ih ⊢
    rw [full, Std.ExtHashMap.getElem?_insert, ih]
    by_cases e : n = a
    · subst e; simp
    · simp only [beq_iff_eq, e, ite_false]
      by_cases x : a < n
      · simp [x, Nat.lt_succ_of_lt x]
      · simp [x, show ¬ a < n + 1 by omega]

/-- A layout of words: slot `q` is the eight bytes from `8 * q`. -/
structure Layout (ι : Type) where
  Here : ι → Prop
  slot : ι → Nat
  word : ι → Nat
  /-- Two entries at the same slot have the same word. -/
  agree : ∀ i j, Here i → Here j → slot i = slot j → word i = word j

variable {ι : Type}

open Classical in
/-- The word at slot `q`, zero if no entry stands there. -/
def Layout.at (L : Layout ι) (q : Nat) : Nat := if h : ∃ i, L.Here i ∧ L.slot i = q then L.word h.choose else 0

theorem Layout.at_here (L : Layout ι) {i : ι} (h : L.Here i) : L.at (L.slot i) = L.word i := by
  have ex : ∃ j, L.Here j ∧ L.slot j = L.slot i := ⟨i, h, rfl⟩
  unfold Layout.at
  rw [dite_eq_left ex]
  exact L.agree _ _ ex.choose_spec.1 h ex.choose_spec.2

theorem Layout.at_none (L : Layout ι) {q : Nat} (h : ∀ i, L.Here i → L.slot i ≠ q) : L.at q = 0 := by
  unfold Layout.at
  rw [dite_eq_right]
  rintro ⟨i, a, b⟩
  exact h i a b

open Classical in
/-- Table bytes come from the layout, all others from `data`. -/
def Layout.byte (L : Layout ι) (Table : Nat → Prop) (data : Nat → BitVec 8) (a : Nat) : BitVec 8 :=
  if Table a then BitVec.ofNat 8 (L.at (a / 8) / 2 ^ (8 * (a % 8))) else data a

theorem Layout.byte_table (L : Layout ι) {Table : Nat → Prop} (data : Nat → BitVec 8) {q i : Nat} (hi : i < 8)
    (h : Table (8 * q + i)) : L.byte Table data (8 * q + i) = BitVec.ofNat 8 (L.at q / 2 ^ (8 * i)) := by
  unfold Layout.byte
  rw [ite_eq_left h, show (8 * q + i) / 8 = q by omega, show (8 * q + i) % 8 = i by omega]

theorem Layout.byte_data (L : Layout ι) {Table : Nat → Prop} (data : Nat → BitVec 8) {a : Nat} (h : ¬ Table a) :
    L.byte Table data a = data a := by
  unfold Layout.byte
  rw [ite_eq_right h]

end CertiFFI.Card.Entry.Interrupted.TwinMemory
end
