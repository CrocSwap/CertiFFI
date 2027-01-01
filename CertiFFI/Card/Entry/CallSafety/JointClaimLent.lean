/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimTold
/-! # The example of a function that lends memory
What is assumed of lent memory (`LentWell`) could be impossible: a size that fits nowhere, an offset that leads into our own stack, a model that only ever answers 0. Then the statement says nothing about the answers that matter. So the author shows ONE call in which
our function really comes to the call, and ONE answer that the model allows and that lends every piece that the header names. The pieces stand in memory already when the call begins, for the function that lends them doesn't make them. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- The model allows the answer `x0` in the call that begins in `v`. It is the whole of x0 (`lendsSound`). -/
def Says.Allows (base : BitVec 64) (own : Own) (h : History) (E : Env) (v : State) (x0 : BitVec 64) : (w : Says) → w.Model → Prop
  | .described d, value => ∃ m out, d.Finds base own h E v m ∧ value (seen d.floats v) m out ∧ d.answer.Holds v (v.regs.gpr.setIfInBounds 0 x0) out.result (lengths d.arrays m.arrays)
  | _, _ => False
/-- There is such an answer with which EVERY piece is there, and each is as `LentWell` says. None of it lies where this call itself may write, so it is the same when the call comes back. -/
def Assumption.CanLend (a : Assumption) (x : a.says.Model) (us : Caller) (base : BitVec 64) (own : Own) (h : History) (E : Env) (writes : BitVec 64 → Prop) (v : State) : Prop :=
  a.lends ≠ [] ∧ ∃ x0 : BitVec 64, x0 ≠ 0 ∧ a.says.Allows base own h E v x0 x ∧
    ∀ l ∈ a.lends.zip (lentFrom (memory v) x0 [] a.lends), ∃ p, l.2.1 = some p ∧ LentWell own h writes v (p, l.2.2, l.1.align) ∧ ∀ q, bytes p l.2.2 q → ¬ (a.contract x us base own h).Changes v q

/-- The judge asks for it beside the certificate, for each assumed function number `k` with `lends`. -/
def Header.ExampleLent (H : Header) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load := .anywhere) : Prop :=
  ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held),
    let hs := H.handed (handed (H.seen s) m)
    let writes := H.writes own (H.allAreas base s hid (stack (H.seen s) m) m ++ H.errnoArea own) hs
    H.Ready allowed stack hs base plan E s own hid m load ∧ ∃ a x how h v,
      (H.ComesTo models base E s own k a x how h v ∧ H.Answered models base E s own h ∧ a.CanLend x H.caller base own h E (writes h) v) ∧ H.LentBefore own writes h
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
