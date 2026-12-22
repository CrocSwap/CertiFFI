/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedCount

/-! Count consumed iterations from zero. The bypass goes directly to the
continuation. Every nonempty path reaches a body with a strictly in-range
index, including its final, falling-through iteration. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc head done : BitVec 64} {pre post : State → Prop} {skipCost enterCost : Nat}

/-- Produce the reached head and the record for its entire prefix. -/
theorem visit (inv : Nat → State → Prop) (n d : Nat)
    (enter : 0 < n → RecordedContractN plan E scope enterCost pc head pre (inv 0))
    (back : ∀ i, i + 1 < n →
      RecordedContractN plan E scope d head head (inv i) (inv (i+1)))
    {i : Nat} (hi : i < n) :
    RecordedContractN plan E scope (enterCost + i*d) pc head pre (inv i) := by
  induction i with
  | zero => simpa using enter hi
  | succ i ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (ih (by omega)).seq (back i hi)

/-- The last iteration executes the exit edge. It cannot supply an
additional visit, even if its updated cursor is a valid one-past address. -/
theorem counted (inv : Nat → State → Prop) (n d : Nat)
    (skip : n = 0 → RecordedContractN plan E scope skipCost pc done pre post)
    (enter : 0 < n → RecordedContractN plan E scope enterCost pc head pre (inv 0))
    (back : ∀ i, i + 1 < n →
      RecordedContractN plan E scope d head head (inv i) (inv (i+1)))
    (exit : ∀ i, i + 1 = n →
      RecordedContractN plan E scope d head done (inv i) post) :
    RecordedContractN plan E scope (if n = 0 then skipCost else enterCost + n*d)
      pc done pre post := by
  cases n with
  | zero => exact skip rfl
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_mul, ← Nat.add_assoc]
    exact (visit inv (k+1) d enter back (Nat.lt_succ_self k)).seq (exit k rfl)

/-- At a site inside the iteration, use the very prefix that brought us
to that site. This includes the effects of any earlier calls in the body. -/
theorem site (inv : Nat → State → Prop) (n d : Nat)
    (enter : 0 < n → RecordedContractN plan E scope enterCost pc head pre (inv 0))
    (back : ∀ i, i + 1 < n →
      RecordedContractN plan E scope d head head (inv i) (inv (i+1)))
    {i localCost : Nat} {atCall : BitVec 64} {ready : State → Prop} (hi : i < n)
    (body : RecordedContractN plan E scope localCost head atCall (inv i) ready) :
    RecordedContractN plan E scope (enterCost + i*d + localCost) pc atCall pre ready :=
  (visit inv n d enter back hi).seq body

section Values
variable {α β : Type} {xs : List α}

/-- Consume exactly the next element. The only value premise is the
author's equation for extending a prefix by a singleton. -/
theorem prefixStep (model : List α → β) (op : β → α → β)
    (step : ∀ p a, op (model p) a = model (p ++ [a])) {i : Nat} (hi : i < xs.length) :
    op (model (xs.take i)) xs[i] = model (xs.take (i+1)) := by
  rw [List.take_succ_eq_append_getElem hi, step]

theorem prefixDone (model : List α → β) (xs : List α) :
    model (xs.take xs.length) = model xs := by simp

end Values

/-- Integer displacements are interpreted modulo the register width.
A memory use additionally needs a separate containment proof. -/
def cursor (base : BitVec 64) (off stride : Int) (i : Nat) :=
  base + BitVec.ofInt 64 (off + stride * (i : Int))

theorem cursorStep (base : BitVec 64) (off stride : Int) (i : Nat) :
    cursor base off stride i + BitVec.ofInt 64 stride = cursor base off stride (i+1) := by
  simp only [cursor, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one,
    ← Int.add_assoc, BitVec.ofInt_add, BitVec.add_assoc]

theorem cursorUse (base : BitVec 64) (off stride disp : Int) (i : Nat) :
    cursor base off stride i + BitVec.ofInt 64 disp = cursor base (off + disp) stride i := by
  unfold cursor
  rw [BitVec.add_assoc, ← BitVec.ofInt_add, Int.add_right_comm]

end CertiFFI.Card.Entry.CallSafety.Loop
end
