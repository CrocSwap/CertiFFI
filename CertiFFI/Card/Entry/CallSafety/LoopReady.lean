/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Assembly

/-! The loop join assembles the full prefix using the lengths of its
segments. The local obligations depend on the actual states and snapshot,
and apply at the resulting prefix regardless of its length expression. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Rows CertiFFI.Card.Entry.CallSafety.Return
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false

theorem Assembly.Ready.reindex {E : Env} {k n i : Nat} {pc : VA} {s u : State}
    {t : StateSnap} {c : Assembly.Context} {r : Row} {p : Prefix E k pc s t u}
    (h : Assembly.Ready c r i p) (q : Prefix E n pc s t u) : Assembly.Ready c r i q := by
  refine ⟨h.reached,h.guard,h.args,h.sp,h.stack,?_⟩
  intro w hw en
  have ok := h.windows w hw en
  exact ⟨ok.alignment,ok.normal,ok.read,ok.write⟩

theorem Loop.nextIndex {x y : VA} {first step i : Nat}
    (before : x = BitVec.ofNat 64 (first + step * i))
    (add : y = x + BitVec.ofNat 64 step) :
    y = BitVec.ofNat 64 (first + step * (i+1)) := by
  rw [add,before,Nat.mul_succ,← Nat.add_assoc,← BitVec.ofNat_add]

theorem Loop.nextAddress {base x y : VA} {stride i : Nat}
    (before : x = base + BitVec.ofNat 64 (stride * i))
    (add : y = x + BitVec.ofNat 64 stride) :
    y = base + BitVec.ofNat 64 (stride * (i+1)) := by
  rw [add,before,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

end CertiFFI.Card.Entry.CallSafety
end
