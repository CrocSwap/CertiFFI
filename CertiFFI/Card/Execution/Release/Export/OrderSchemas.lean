/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP2

open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
namespace CertiFFI.Card.Execution.Release.Export.Order
set_option autoImplicit false
public section

/-- Generate ordering proofs recursively. A visible write or terminal call switches
the remaining proof to absence of calls and raises. SEE writes permit further calls. -/
macro "fault_error_order" : tactic =>
  `(tactic| (repeat' first
    | intro _
    | assumption
    | apply errorOrder_done
    | apply errorOrder_raise
    | apply errorOrder_setRegs_see
    | apply errorOrder_setRegs_of_returns
    | (apply errorOrder_call_nonterm; (· intro s; exact fun h => False.elim h))
    | (apply errorOrder_call_term; (· intro s; exact True.intro))
    | apply errorOrder_bump
    | apply errorOrder_skip
    | apply errorOrder_peek
    | apply errorOrder_test
    | apply errorOrder_choose
    | constructor))

theorem ordered_guard_write (g h : State → Regs → Regs) (fp : Footprint)
    (b : Barrier) (test : State → Bool) (hint : SystemHintOp) :
    ErrorOrder (.setRegs g [.bInt .SEE]
      (.call (fun _ => .barrier b) (fun _ =>
        .test test (.setRegs h fp .done)
          (.call (fun _ => .userSys (.hint hint)) fun _ => .setRegs h fp .done)))) := by
  fault_error_order

end
end CertiFFI.Card.Execution.Release.Export.Order
