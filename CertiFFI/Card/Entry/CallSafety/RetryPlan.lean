/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Interrupted
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan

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

/-- A row that is retried at alignment 8 is retried at alignment 16. The save of a register pair is
listed at 16, because SP is checked for 16 bytes. Its two stores need 8. -/
theorem ofHalf {op : Listing.Op} (half : Interrupt.Entry.CT0ReplayPlan.Replayable op 8) :
    Interrupt.Entry.CT0ReplayPlan.Replayable op 16 := by
  intro E P p r
  refine half (E := E) ⟨r.code, r.cursor, r.plain, r.nr, ?_⟩
  have access := r.access
  revert access
  cases shape op with
  | unsupported => exact id
  | noData => exact id
  | memory d =>
    exact fun v => ⟨v.stack, by decide,
      ⟨v.span.low, by have := v.span.aligned; omega, v.span.covers⟩, v.permission⟩

/-! ### Entry conditions at `Interrupted.cleared E`

The certificate is used at `cleared E`. No entry condition reads `E.clears`, so each carries over. -/
section Cleared
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.OpStep Interrupted
variable {E : Region.Env} {s : IsaWitness.Std.State} {b : BitVec 64} {n : Nat}

theorem safe_cleared (h : E.Safe) : (cleared E).Safe := ⟨h.region, h.miss, h.low, h.clear⟩

theorem write_cleared (h : WriteNormalOK E s b n) : WriteNormalOK (cleared E) s b n :=
  ⟨⟨h.access, h.inW⟩, h.normal⟩

theorem budget_cleared (h : ByteBudget E s b n) : ByteBudget (cleared E) s b n :=
  ⟨⟨h.alignBot, h.alignBits, h.normal, h.w16, h.low, h.inW⟩, h.byte⟩

theorem placed_cleared {plan : AccessPlan} {t : Listing.Text} {width : Nat → Nat}
    (h : Layout.Placed plan E b t width) : Layout.Placed plan (cleared E) b t width :=
  ⟨h.code, h.planAt, h.positive, h.valid⟩

end Cleared

/-- Prove an entry condition for `cleared E` from the same condition for `E`. The last two cases
are a caller with the functions it reaches, and the array conditions of a writing function. -/
syntax "clear_entry " ident : tactic
macro_rules
  | `(tactic| clear_entry $h) => `(tactic| first
      | exact $h
      | exact placed_cleared $h
      | exact safe_cleared $h
      | exact budget_cleared $h
      | exact ⟨by have l := And.left $h; clear_entry l, by have r := And.right $h; clear_entry r⟩
      | (cases $h:ident; constructor <;> first
          | assumption
          | (intros; apply write_cleared; solve_by_elim)))

end CertiFFI.Card.Entry.CallSafety.RetryPlan
end
