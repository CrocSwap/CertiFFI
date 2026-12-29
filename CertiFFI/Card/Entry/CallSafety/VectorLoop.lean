/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdRecord

/-! Loops with vector instructions. `I k` says what is true at the head `h` of the loop after `k` rounds. It can speak of everything:
registers, vector registers and memory. A loop with ordinary instructions only has its rules in Loop.lean. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord.Contract
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {p h z : BitVec 64} {P R : State → Prop} {a b d r e : Nat}

/-- `n` rounds of `d` instructions each, from the head to the head. `n` may be 0. -/
theorem repeatBody (I : Nat → State → Prop) (n d : Nat)
    (body : ∀ i < n, Contract plan E scope d h h (I i) (I (i+1))) :
    Contract plan E scope (n*d) h h (I 0) (I n) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    intro s here init
    exact ⟨s, ⟨.refl _ _, fun _ k => ⟨[], [k], [], .nil _ _, rfl, fun _ f => by cases f⟩⟩, here, init⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih fun i hi => body i (by omega)).seq (body n (by omega))

/-- A loop with `n` rounds and its test at the end. `skip`: the way past the loop for `n = 0`. `enter`: the way to the head. `back`: a round that
goes on. `last`: the round that leaves the loop. -/
theorem counted (I : Nat → State → Prop) (n d : Nat)
    (skip : n = 0 → Contract plan E scope a p z P R)
    (enter : 0 < n → Contract plan E scope b p h P (I 0))
    (back : ∀ i, i+1 < n → Contract plan E scope d h h (I i) (I (i+1)))
    (last : ∀ i, i+1 = n → Contract plan E scope d h z (I i) R) :
    Contract plan E scope (if n = 0 then a else b+n*d) p z P R := by
  cases n with
  | zero => exact skip rfl
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), Nat.succ_mul, ← Nat.add_assoc]
    exact ((enter (by omega)).seq (repeatBody I n d fun i hi => back i (by omega))).seq (last n rfl)

/-- A search through `xs` that stops at the first element with `hit`, or behind the last one. `Q j` is what holds at the end if that is element `j`, and
`Q xs.length` if there is none. -/
theorem firstStop {α : Type} (xs : List α) (hit : α → Bool)
    (I Q : Nat → State → Prop)
    (skip : xs.length = 0 → Contract plan E scope a p z P (Q xs.length))
    (enter : 0 < xs.length → Contract plan E scope b p h P (I 0))
    (back : ∀ i, ∀ hi : i+1 < xs.length, hit (xs[i]'(by omega)) = false →
      Contract plan E scope d h h (I i) (I (i+1)))
    (stop : ∀ i, ∀ hi : i < xs.length, hit xs[i] = true →
      Contract plan E scope r h z (I i) (Q i))
    (last : ∀ i, ∀ hi : i+1 = xs.length, hit (xs[i]'(by omega)) = false →
      Contract plan E scope e h z (I i) (Q xs.length)) :
    Contract plan E scope
      (if xs.length = 0 then a else b + min (xs.findIdx hit) (xs.length-1)*d +
        if xs.findIdx hit < xs.length then r else e)
      p z P (Q (xs.findIdx hit)) := by
  have le := List.findIdx_le_length (xs := xs) (p := hit)
  by_cases empty : xs.length = 0
  · rw [ite_eq_left empty, show xs.findIdx hit = xs.length by omega]
    exact skip empty
  rw [ite_eq_right empty]
  have miss (i : Nat) (hi : i < xs.findIdx hit) :
      hit (xs[i]'(by omega)) = false := by
    simpa using List.not_of_lt_findIdx hi
  have walk := (enter (by omega)).seq
    (repeatBody I (min (xs.findIdx hit) (xs.length-1)) d fun i hi =>
      back i (by omega) (miss i (by omega)))
  by_cases found : xs.findIdx hit < xs.length
  · rw [ite_eq_left found]
    rw [Nat.min_eq_left (by omega : xs.findIdx hit ≤ xs.length-1)] at walk ⊢
    exact walk.seq (stop _ found List.findIdx_getElem)
  · rw [ite_eq_right found]
    rw [Nat.min_eq_right (by omega : xs.length-1 ≤ xs.findIdx hit)] at walk ⊢
    rw [show xs.findIdx hit = xs.length by omega]
    exact walk.seq (last _ (by omega) (miss (xs.length-1) (by omega)))
end CertiFFI.Card.Entry.CallSafety.SimdRecord.Contract
end
