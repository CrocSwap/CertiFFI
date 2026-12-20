/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Reference

@[expose] public section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

/-- Reference bytes of a scalar or pair, with alignment per element. -/
structure SpanAt (P : VA → Prop) (addr : VA) (size align : Nat) : Prop where
  low : addr.toNat + size ≤ 2 ^ 55
  aligned : addr.toNat % align = 0
  covers : ∀ i < size, P (addr + BitVec.ofNat 64 i)

variable {P : VA → Prop} {addr : VA} {size align : Nat}

theorem SpanAt.tagged (h : SpanAt P addr size align) {i : Nat} (hi : i < size) :
    TagClosed P (addr + BitVec.ofNat 64 i) := ⟨_,h.covers i hi,rfl⟩

theorem SpanAt.narrow (h : SpanAt P addr size align) {b : VA} {n a : Nat}
    (off : Nat) (fits : off + n ≤ size) (start : b = addr + BitVec.ofNat 64 off)
    (al : b.toNat % a = 0) : SpanAt P b n a := by
  refine ⟨?_,al,?_⟩
  · have := h.low
    rw [start,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [start,BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.covers _ (by omega)

end CertiFFI.Card.Interrupt
end
