/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.FunctionalAdapter

/-! Remove a continuation from an access plan while retaining a whole
callee listing. The test concerns its loaded interval, allowing application
to a nested call even when earlier continuations have already been removed. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Layout
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
set_option autoImplicit false

def outside (base : BitVec 64) (t : Listing.Text) (resume : BitVec 64) : Bool :=
  let start := (base + t.entry).toNat
  let stop := start + 4 * t.count
  decide (stop ≤ 2^55 ∧ (resume.toNat < start ∨ stop ≤ resume.toNat))

variable {base resume : BitVec 64} {t : Listing.Text} {width : Nat → Nat}
  {plan : AccessPlan} {E : Env}

theorem outside_ne (check : outside base t resume = true) (i : Nat) (hi : i < t.count) :
    pc base t i ≠ resume := by
  simp only [outside, decide_eq_true_eq] at check
  have addr := pcNat (base := fun _ => base) hi check.1
  change (pc base t i).toNat = (base + t.entry).toNat + 4 * i at addr
  intro eq
  rw [eq] at addr
  omega

theorem Placed.omit (h : Placed plan E base t width) (resume : BitVec 64)
    (check : outside base t resume = true) :
    Placed (omitPC plan resume) E base t width := by
  refine ⟨h.code,?_,h.positive,h.valid⟩
  intro i hi
  simpa [omitPC, outside_ne check i hi] using h.planAt i hi

end CertiFFI.Card.Entry.CallSafety.Layout
end
