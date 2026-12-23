/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Std

/-! A deterministic visit either returns a value or updates all loop values
together. The generator proves the two segment rules for its execution
predicate. The author never has to mention that predicate or segment costs. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.ValueLoop
set_option autoImplicit false

variable {V R : Type}

structure Laws (visit : V → R ⊕ V) (initial : V) (answer : R)
    (inv : V → Prop) (rank : V → Nat) : Prop where
  init : inv initial
  preserve : ∀ v w, inv v → visit v = .inr w → inv w
  decrease : ∀ v w, inv v → visit v = .inr w → rank w < rank v
  finish : ∀ v y, inv v → visit v = .inl y → y = answer

/-- Fuel bounds back edges only. Even at zero the final visit is charged. -/
def steps (visit : V → R ⊕ V) (cost : V → Nat) : Nat → V → Nat
  | 0, v => cost v
  | n+1, v => match visit v with
    | .inl _ => cost v
    | .inr w => cost v + steps visit cost n w

/-- Instantiate P with an exact-length recorded contract from the head.
The segment rules must establish the actual return or link to the next
head. Neither progress nor a bound on the result is assumed of the input. -/
theorem run {visit : V → R ⊕ V} {initial : V} {answer : R}
    {inv : V → Prop} {rank : V → Nat}
    (laws : Laws visit initial answer inv rank)
    (cost : V → Nat) (P : V → R → Nat → Prop)
    (exit : ∀ v y, inv v → visit v = .inl y → P v y (cost v))
    (back : ∀ v w y n, inv v → visit v = .inr w → P w y n → P v y (cost v + n)) :
    P initial answer (steps visit cost (rank initial) initial) := by
  suffices h : ∀ n v, inv v → rank v ≤ n → P v answer (steps visit cost n v) from
    h _ initial laws.init (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro v hv hb
    cases e : visit v with
    | inl y =>
      rw [laws.finish v y hv e] at e
      exact exit v answer hv e
    | inr w =>
      have := laws.decrease v w hv e
      omega
  | succ n ih =>
    intro v hv hb
    cases e : visit v with
    | inl y =>
      rw [laws.finish v y hv e] at e
      simpa only [steps, e] using exit v answer hv e
    | inr w =>
      have := laws.decrease v w hv e
      simpa only [steps, e] using
        back v w answer _ hv e (ih w (laws.preserve v w hv e) (by omega))

end CertiFFI.Card.Entry.CallSafety.ValueLoop
