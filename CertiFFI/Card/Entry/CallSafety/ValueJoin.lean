/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ValueLoop
public import CertiFFI.Card.Entry.CallSafety.LoopJoin

/-! Bind a value visit to the selected recorded path at a loop head.
The structural bounds are independent of the author's invariant. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.ValueLoop
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false

variable {V R : Type} {plan : AccessPlan} {E : Env}
  {scope : BitVec 64 → Prop} {head : BitVec 64}

/-- The generator establishes reachability bounds, preservation of the
register interpretation and a recorded segment for each outgoing edge.
Only value goals need the author's invariant. -/
theorem recorded {visit : V → R ⊕ V} {initial : V} {answer : R}
    {inv : V → Prop} {rank : V → Nat}
    (laws : Laws visit initial answer inv rank)
    (cost : V → Nat) (atHead : V → State → Prop) (done : R → State → Prop)
    (exit : ∀ v y, inv v → visit v = .inl y →
      Loop.ReturnedN plan E scope (cost v) head (atHead v) (done y))
    (back : ∀ v w, inv v → visit v = .inr w →
      RecordedContractN plan E scope (cost v) head head (atHead v) (atHead w)) :
    Loop.ReturnedN plan E scope (steps visit cost (rank initial) initial)
      head (atHead initial) (done answer) :=
  run laws cost
    (fun v y n => Loop.ReturnedN plan E scope n head (atHead v) (done y))
    exit (fun v w _ _ hv e tail => Loop.returnAfter (back v w hv e) tail)

/-- Separate generated bounds from the pure preservation and decrease goals. -/
theorem bounded {visit : V → R ⊕ V} {initial : V} {answer : R}
    {inv bound : V → Prop} {rank : V → Nat}
    (start : bound initial)
    (closed : ∀ v w, bound v → visit v = .inr w → bound w)
    (init : inv initial)
    (preserve : ∀ v w, bound v → inv v → visit v = .inr w → inv w)
    (decrease : ∀ v w, bound v → inv v → visit v = .inr w → rank w < rank v)
    (finish : ∀ v y, bound v → inv v → visit v = .inl y → y = answer) :
    Laws visit initial answer (fun v => bound v ∧ inv v) rank where
  init := ⟨start, init⟩
  preserve v w h e := ⟨closed v w h.1 e, preserve v w h.1 h.2 e⟩
  decrease v w h e := decrease v w h.1 h.2 e
  finish v y h e := finish v y h.1 h.2 e

/-- A scaled element fits in the granted half-open span, including when the
exclusive end is exactly the address ceiling. -/
theorem scaled {base size n i : Nat} (hi : i < n)
    (extent : base + size * n ≤ 2^55) :
    base + size * i + size ≤ base + size * n ∧ base + size * i < 2^64 := by
  have h := Nat.mul_le_mul_left size (show i + 1 ≤ n from hi)
  rw [Nat.mul_succ] at h
  omega

theorem splitRange {lo hi n : Nat} (active : lo < hi) (within : hi ≤ n) :
    let i := lo + (hi - lo) / 2
    lo ≤ i ∧ i < hi ∧ i < n ∧ i + 1 ≤ hi ∧
      hi - (i + 1) < hi - lo ∧ i - lo < hi - lo := by
  dsimp only
  omega

theorem shrink {v radix : Nat} (positive : 0 < v) (large : 1 < radix) :
    v / radix < v := Nat.div_lt_self positive large

end CertiFFI.Card.Entry.CallSafety.ValueLoop
end
