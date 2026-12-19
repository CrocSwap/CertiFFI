/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CardDefs

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- D-CT0LAYOUT's secret set at this entry. A missing read contributes
no address. The separate LimbPAs obligation enforces every successful read. -/
def operandPAs (s : State) (pa pb : BitVec 64) (q : Nat) : Prop :=
  ∃ o, (o = pa ∨ o = pb) ∧ ∃ i < 32, el0ReadPA? s (o + 8#64 + BitVec.ofNat 64 i) = some q

theorem operand_read {s : State} {pa pb o : BitVec 64} (ho : o = pa ∨ o = pb)
    (i : Nat) (hi : i < 32) (c : Cfg) (hc : cfgAt s (o + 8#64 + BitVec.ofNat 64 i) = some c)
    (q : Nat) (u : Option LeafUpdate)
    (hr : okResult (translate c (memOf s) ⟨false, true, false, true⟩
      (o + 8#64 + BitVec.ofNat 64 i)) = some (q, u)) :
    operandPAs s pa pb q := by
  exact ⟨o, ho, i, hi, by simp [el0ReadPA?, hc, hr]⟩

/-- Any common security label covering the two operands contains these
physical addresses, even if they alias each other. -/
theorem operand_subset {s : State} {pa pb : BitVec 64} {sec : Nat → Prop}
    (a : LimbPAs pa sec s) (b : LimbPAs pb sec s) :
    ∀ q, operandPAs s pa pb q → sec q := by
  rintro q ⟨o, ho, i, hi, read⟩
  have limbs : LimbPAs o sec s := by rcases ho with rfl | rfl <;> assumption
  cases hc : cfgAt s (o + 8#64 + BitVec.ofNat 64 i) with
  | none => simp [el0ReadPA?, hc] at read
  | some c =>
    cases hr : okResult (translate c (memOf s) ⟨false, true, false, true⟩
        (o + 8#64 + BitVec.ofNat 64 i)) with
    | none => simp [el0ReadPA?, hc, hr] at read
    | some pair =>
      obtain ⟨p, u⟩ := pair
      have eq : p = q := by simpa [el0ReadPA?, hc, hr] using read
      subst q
      exact (limbs i hi).2.2 c hc p u hr

/-- The precise code exclusion needed by CT0 on this physical layout.
The fetch addresses include all four bytes of each successful word. -/
theorem code_exclusion (s : State) (base pa pb : BitVec 64) :
    CodePAs base (operandPAs s pa pb) s ↔
      ∀ j < 35, ∀ q, el0FetchPA? s (base + BitVec.ofNat 64 (4 * j)) = some q →
        ∀ n < 4, ∀ o, o = pa ∨ o = pb → ∀ i < 32,
          el0ReadPA? s (o + 8#64 + BitVec.ofNat 64 i) ≠ some (q + n) := by
  constructor
  · intro ok j hj q fetch n hn o ho i hi read
    cases hc : cfgAt s (base + BitVec.ofNat 64 (4 * j)) with
    | none => simp [el0FetchPA?, hc] at fetch
    | some c =>
      cases hr : okResult (translate c (memOf s) ⟨true, false, false, true⟩
          (base + BitVec.ofNat 64 (4 * j))) with
      | none => simp [el0FetchPA?, hc, hr] at fetch
      | some pair =>
        obtain ⟨p, u⟩ := pair
        have eq : p = q := by simpa [el0FetchPA?, hc, hr] using fetch
        subst q
        exact ok j hj c hc p u hr n hn ⟨o, ho, i, hi, read⟩
  · rintro apart j hj c hc p u hr n hn ⟨o, ho, i, hi, read⟩
    exact apart j hj p (by simp [el0FetchPA?, hc, hr]) n hn o ho i hi read

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
