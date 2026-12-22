/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.SpanAt
public import CertiFFI.Card.Walk.ByteBudget

/-! Derive the plan's alignment at each access from the caller's window.
The producer supplies scope coverage separately from memory permissions. -/
@[expose] public section
namespace CertiFFI.Card
open OSWitness.Machine Interrupt Walk.Region Walk.OpStep IsaWitness.Std
set_option autoImplicit false

variable {P : VA → Prop} {p q : VA} {n m a d : Nat}

/-- Both the base guarantee and the displacement must support the requested alignment. -/
theorem Interrupt.SpanAt.subspan (h : SpanAt P p n a) (off : Nat) (fit : off + m ≤ n)
    (start : q = p + BitVec.ofNat 64 off) (baseAlign : d ∣ a) (offAlign : d ∣ off) :
    SpanAt P q m d := by
  apply h.narrow off fit start
  have low := h.low
  rw [start,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + off < 2^64 by omega)]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans baseAlign
    (Nat.dvd_of_mod_eq_zero h.aligned)) offAlign)

namespace Walk.CalleeFrame
variable {E : Env} {s : State}

theorem ByteBudget.scopeSpan (b : ByteBudget E s p n)
    (covers : ∀ j < n, P (p + BitVec.ofNat 64 j)) : SpanAt P p n 16 :=
  ⟨b.low,beq_iff_eq.mp b.alignBot,covers⟩

/-- Emit one displacement proof for both the footprint and the store permission. -/
theorem ByteBudget.storeSpan (b : ByteBudget E s p n) (h : SpanAt P p n a)
    (off : Nat) (fit : off + m ≤ n) (start : q = p + BitVec.ofNat 64 off)
    (baseAlign : d ∣ a) (offAlign : d ∣ off) :
    SpanAt P q m d ∧ WriteNormalOK E s q m := by
  refine ⟨h.subspan off fit start baseAlign offAlign,?_⟩
  rw [start]
  exact b.write off m fit

end Walk.CalleeFrame
end CertiFFI.Card
end
