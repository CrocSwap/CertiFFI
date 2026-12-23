/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Loop

/-! Change coordinates from a block-local register equation to an induction
fact. A counter needs a nonwrapping bound. Address equations are modular,
with permissions and bounds supplied separately by the span proof. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Loop
set_option autoImplicit false

variable {x y : BitVec 64}

theorem increase (first step n i : Nat) (hi : i < n)
    (limit : first + step * n < 2^64)
    (before : x.toNat = first + step * i) (add : y = x + BitVec.ofNat 64 step) :
    y.toNat = first + step * (i+1) := by
  have le := Nat.mul_le_mul_left step (show i+1 ≤ n from hi)
  rw [Nat.mul_succ] at le ⊢
  rw [add, BitVec.toNat_add, before, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show step < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem advance {base : BitVec 64} {off stride : Int} {i : Nat}
    (before : x = cursor base off stride i) (add : y = x + BitVec.ofInt 64 stride) :
    y = cursor base off stride (i+1) := by
  rw [add, before, cursorStep]

theorem offset {base : BitVec 64} {off : Int} (disp : Int)
    (before : x = base + BitVec.ofInt 64 off) (add : y = x + BitVec.ofInt 64 disp) :
    y = base + BitVec.ofInt 64 (off+disp) := by
  rw [add, before, BitVec.add_assoc, BitVec.ofInt_add]

end CertiFFI.Card.Entry.CallSafety.Loop
end
