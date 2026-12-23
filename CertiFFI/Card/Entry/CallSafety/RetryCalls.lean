/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.RetryPlan
public import CertiFFI.Card.Entry.CallSafety.KnownCall

/-! The retry condition for the joint access plan of a function and all functions it reaches. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.RetryPlan
set_option autoImplicit false

/-- With calls, the plan joins the caller and every function it reaches. -/
theorem both {p q : AccessPlan} (hp : Retries p) (hq : Retries q) : Retries (KnownCall.both p q) := by
  intro pc op d h
  unfold KnownCall.both at h
  cases left : p pc with
  | none => rw [left] at h; exact hq pc op d h
  | some x => rw [left] at h; exact hp pc op d (left.trans h)

end CertiFFI.Card.Entry.CallSafety.RetryPlan
end
