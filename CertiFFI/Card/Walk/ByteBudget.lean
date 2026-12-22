/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CalleeFrame

/-! Construct store permissions for arbitrary subranges of a stack
budget from per-byte store access. This supports accesses that cross
the boundaries between aligned register-pair slots. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open Region OpStep
open CertiFFI.Card.Rules.Release.Export
open KitMem IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

theorem StoreAccess.ofBytes {s : State} {p : BitVec 64} {n : Nat}
    (low : p.toNat + n ≤ 2^55)
    (bytes : ∀ j, j < n → StoreAccess s (p + BitVec.ofNat 64 j) 1) :
    StoreAccess s p n := by
  refine ⟨⟨?_,?_,?_⟩,?_,low⟩
  · intro x hx j hj pa hpa hread
    obtain ⟨k,hk,tag⟩ := (bytes j hj).alias.1 x hx 0 (by decide) pa
      (by simpa using hpa) hread
    obtain rfl : k = 0 := by omega
    exact ⟨j,hj,by simpa using tag⟩
  · intro j hj pa hpa
    exact (bytes j hj).alias.2.1 0 (by decide) pa (by simpa using hpa)
  · intro x pa hx hread j hj
    simpa using (bytes j hj).alias.2.2 x pa hx hread 0 (by decide)
  · intro j hj
    simpa using (bytes j hj).wr 0 (by decide)

namespace CalleeFrame

structure ByteBudget (E : Env) (s : State) (p : BitVec 64) (size : Nat) : Prop
    extends StackBudget E s p size where
  byte : ∀ j, j < size → StoreAccess s (p + BitVec.ofNat 64 j) 1

variable {E : Env} {s : State} {p : BitVec 64} {size : Nat}

open IsaWitness.Std.UserView in
theorem ByteBudget.carry {t : State} (h : ByteBudget E s p size)
    (w : Walks (seeReset s) (seeReset t)) : ByteBudget E t p size :=
  ⟨h.toStackBudget.carry w, fun j hj => (h.byte j hj).carry w⟩

theorem ByteBudget.write (h : ByteBudget E s p size) (off n : Nat) (fit : off + n ≤ size) :
    WriteNormalOK E s (p + BitVec.ofNat 64 off) n := by
  refine ⟨⟨StoreAccess.ofBytes ?_ ?_,fun q hq => h.inW q (inFoot_sub_window fit hq)⟩,?_⟩
  · have := h.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.byte _ (by omega)
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.normal _ (by omega)

/-- Rebase a byte budget at the live stack pointer. The caller can then
use the same SP-relative obligations as a callee's memory contract. -/
theorem ByteBudget.belowSP {sp : BitVec 64} (h : ByteBudget E s p size)
    (top : sp = p + BitVec.ofNat 64 size) :
    ByteBudget E s (sp + -BitVec.ofNat 64 size) size := by
  rw [top, BitVec.add_neg_eq_sub, BitVec.add_sub_cancel]
  exact h

theorem ByteBudget.slice (h : ByteBudget E s p size) (k m : Nat) (fit : 16*k + m ≤ size) :
    ByteBudget E s (p + BitVec.ofNat 64 (16*k)) m := by
  refine ⟨h.toStackBudget.sub k m fit,?_⟩
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.byte _ (by omega)

end CalleeFrame
end CertiFFI.Card.Walk
end
