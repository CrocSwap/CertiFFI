/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Loop

/-! Instantiate a counted path with the value on the consumed prefix.
Both the bypass and entry reach their respective targets at the same cost.
No element is required on the empty path. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
  {pc head done : BitVec 64} {pre : State → Prop} {enterCost : Nat}

theorem array {α β : Type} (xs : List α) (inv f : List α → β)
    (op : β → α → β) (zero : β)
    (atHead : Nat → β → State → Prop) (atDone : β → State → Prop) (d : Nat)
    (init : zero = inv [])
    (step : ∀ p a, op (inv p) a = inv (p ++ [a]))
    (exitEq : ∀ ys, inv ys = f ys)
    (skip : xs.length = 0 → RecordedContractN plan E scope enterCost pc done pre (atDone zero))
    (enter : 0 < xs.length →
      RecordedContractN plan E scope enterCost pc head pre (atHead 0 zero))
    (back : ∀ i, ∀ _hi : i+1 < xs.length,
      RecordedContractN plan E scope d head head (atHead i (inv (xs.take i)))
        (atHead (i+1) (op (inv (xs.take i)) (xs[i]'(by omega)))))
    (exit : ∀ i, ∀ _hi : i+1 = xs.length,
      RecordedContractN plan E scope d head done (atHead i (inv (xs.take i)))
        (atDone (op (inv (xs.take i)) (xs[i]'(by omega))))) :
    RecordedContractN plan E scope (enterCost + xs.length*d) pc done pre (atDone (f xs)) := by
  have cost : (if xs.length = 0 then enterCost else enterCost + xs.length*d) =
      enterCost + xs.length*d := by
    split
    · rename_i h
      simp [h]
    · rfl
  rw [← cost]
  refine counted (head := head) (fun i => atHead i (inv (xs.take i))) xs.length d ?_ ?_ ?_ ?_
  · intro h
    have empty : xs = [] := List.length_eq_zero_iff.mp h
    have eq : f xs = zero := (exitEq xs).symm.trans ((congrArg inv empty).trans init.symm)
    rw [eq]
    exact skip h
  · intro h
    simpa only [List.take_zero, init] using enter h
  · intro i h
    have edge := back i h
    rw [prefixStep inv op step (show i < xs.length by omega)] at edge
    exact edge
  · intro i h
    have edge := exit i h
    rw [prefixStep inv op step (show i < xs.length by omega), h, prefixDone inv xs, exitEq xs] at edge
    exact edge

end CertiFFI.Card.Entry.CallSafety.Loop
end
