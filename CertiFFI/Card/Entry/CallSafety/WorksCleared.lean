/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Works
public import CertiFFI.Card.Entry.CallSafety.RetryPlan

/-! The conditions of `Works` at `Interrupted.cleared E`. The interrupted form of a certificate uses it there. `cleared E` differs
from `E` only in the promise about `BTYPE`, which no condition of a header reads. So each condition carries over. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk.Region CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Entry.Interrupted (cleared)
open IsaWitness.Std
set_option autoImplicit false

variable {E : Env} {s : State}

theorem writeGrant_cleared {b : BitVec 64} {n : Nat} (h : Access.WriteGrant E s b n) : Access.WriteGrant (cleared E) s b n :=
  ⟨h.toNormal, h.byte, h.inW⟩

theorem blockGiven_cleared {b : Block} {x : Contents b.parts} (h : BlockGiven b E s x) : BlockGiven b (cleared E) s x :=
  ⟨h.some, h.low, h.aligned, h.read, fun w => writeGrant_cleared (h.write w)⟩

theorem arrayGiven_cleared {a : ArrayArg} {xs : List (BitVec (a.size * 8))} (h : ArrayGiven a E s xs) :
    ArrayGiven a (cleared E) s xs :=
  ⟨h.count, h.low, h.aligned, h.read, fun w => writeGrant_cleared (h.write w)⟩

theorem all_cleared : ∀ {bs : List Block} {xs : Ins bs}, All E s bs xs → All (cleared E) s bs xs
  | [], _, _ => trivial
  | b :: _, x, h => by
    refine ⟨?_, all_cleared h.2⟩
    have first := h.1
    revert first
    cases OrNull.option b.null x.1 with
    | none => exact id
    | some _ => exact blockGiven_cleared

theorem supply_cleared : ∀ {more : List ArrayArg} {ys : Rows more}, Supply E s more ys → Supply (cleared E) s more ys
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨arrayGiven_cleared h.1, supply_cleared h.2⟩

theorem stackGiven_cleared {n : Nat} (h : StackGiven n E s) : StackGiven n (cleared E) s :=
  ⟨budget_cleared h.bytes, h.room, h.low, h.aligned⟩

theorem stack_cleared {n : Nat} (h : n ≠ 0 → StackGiven n E s) : n ≠ 0 → StackGiven n (cleared E) s :=
  fun some => stackGiven_cleared (h some)

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
