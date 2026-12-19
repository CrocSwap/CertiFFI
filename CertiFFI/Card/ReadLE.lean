/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.UserView.Interface.Abi

public section
namespace CertiFFI.Card.ByteView
open IsaWitness.Std.UserView.Abi

/-- Project a successful read onto one byte of the underlying memory view. -/
theorem byteOfRead (v : View) (p : VA) (n x : Nat)
    (hr : readLE v p n = some x) (i : Nat) (hi : i < n) :
    v.mem (addr p i) = some (BitVec.ofNat 8 (x / 2 ^ (8 * i))) := by
  induction n generalizing p x i with
  | zero => omega
  | succ n ih =>
    simp only [readLE, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hr
    obtain ⟨b, hb, y, hy, eq⟩ := hr
    have hx := Option.some.inj eq
    subst x
    have bound := b.isLt
    cases i with
    | zero =>
      rw [show addr p 0 = p from BitVec.add_zero _, hb]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega
    | succ i =>
      rw [show addr p (i + 1) = addr (addr p 1) i by
        unfold addr
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1]]
      rw [ih _ _ hy i (by omega), Nat.mul_succ, Nat.add_comm (8 * i), Nat.pow_add,
        ← Nat.div_div_eq_div_mul, show (b.toNat + 256 * y) / 2 ^ 8 = y by omega]

end CertiFFI.Card.ByteView
