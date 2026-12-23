/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Interrupted
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan

/-! From one retry proof per listing row to the retry condition on a whole access plan. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Walk CertiFFI.Card.Entry.Interrupted
set_option autoImplicit false

/-- Every instruction that the plan allows may be interrupted and retried. -/
def Retries (plan : AccessPlan) : Prop := ∀ pc op d, plan pc = some (op, d) → Retry op d

/-- A planned row is a row of one of the listings. -/
theorem planned {base : Listing.Text → BitVec 64} {width : Listing.Text → Nat → Nat}
    {ts : List Listing.Text} {q : BitVec 64} {op : Listing.Op} {d : Nat}
    (h : Layout.plan base width ts q = some (op, d)) :
    ∃ t ∈ ts, ∃ i < t.count, op = t.op i ∧ d = width t i := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    simp only [Layout.plan] at h
    split at h
    · rename_i hit
      cases h
      exact ⟨t, .head _, _, hit.1, rfl, rfl⟩
    · obtain ⟨u, mem, rest⟩ := ih h
      exact ⟨u, .tail _ mem, rest⟩

theorem ofRows {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat}
    (rows : ∀ i < t.count, Retry (t.op i) (width i)) :
    Retries (Layout.plan (fun _ => base) (fun _ => width) [t]) := by
  intro pc op d h
  obtain ⟨u, mem, i, hi, rfl, rfl⟩ := planned h
  obtain rfl := List.mem_singleton.mp mem
  exact rows i hi

/-- With calls, the plan joins the caller and every function it reaches. -/
theorem both {p q : AccessPlan} (hp : Retries p) (hq : Retries q) : Retries (KnownCall.both p q) := by
  intro pc op d h
  unfold KnownCall.both at h
  cases left : p pc with
  | none => rw [left] at h; exact hq pc op d h
  | some x => rw [left] at h; exact hp pc op d (left.trans h)

end CertiFFI.Card.Entry.CallSafety.RetryPlan
end
