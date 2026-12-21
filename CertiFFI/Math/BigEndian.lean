/- SPDX-License-Identifier: Apache-2.0 -/
module

/-! Extracting bytes from a big-endian base-256 fold. -/
@[expose] public section
namespace CertiFFI.Math.BigEndian
set_option autoImplicit false

def decode (xs : List UInt8) := xs.foldl (fun n b => n * 256 + b.toNat) 0

theorem snoc (xs : List UInt8) (b : UInt8) :
    decode (xs ++ [b]) = decode xs * 256 + b.toNat := by
  simp [decode, List.foldl_append]

theorem byte_at (xs : List UInt8) (i : Nat) (h : i < xs.length) :
    (decode xs >>> (8 * (xs.length - 1 - i))).toUInt8 = xs[i] := by
  suffices aux : ∀ ys : List UInt8, ∀ hi : i < ys.reverse.length,
      (decode ys.reverse >>> (8 * (ys.reverse.length - 1 - i))).toUInt8 =
        ys.reverse[i]'hi from by
    simpa only [List.reverse_reverse] using aux xs.reverse (by simpa using h)
  intro ys
  induction ys with
  | nil => simp
  | cons b ys ih =>
    rw [List.reverse_cons]
    intro hi
    have small : b.toNat < 256 := b.toBitVec.isLt
    rw [snoc]
    by_cases lt : i < ys.reverse.length
    · rw [List.getElem_append_left lt, List.length_append, List.length_singleton,
        show ys.reverse.length + 1 - 1 - i = (ys.reverse.length - 1 - i) + 1 by omega,
        Nat.mul_add, Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_comm (2 ^ _),
        ← Nat.div_div_eq_div_mul]
      rw [show (decode ys.reverse * 256 + b.toNat) / 2^8 = decode ys.reverse by omega,
        ← Nat.shiftRight_eq_div_pow]
      exact ih lt
    · have e : i = ys.reverse.length := by simp only [List.length_append, List.length_singleton] at hi; omega
      subst i
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [List.length_append, List.length_singleton,
        Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, Nat.shiftRight_zero]
      apply UInt8.toNat_inj.mp
      change (decode ys.reverse * 256 + b.toNat) % 256 = b.toNat
      omega

theorem fold_indices {n : Nat} (f : Fin n → UInt8) :
    decode (List.ofFn f) =
      (List.finRange n).foldl (fun x i => x * 256 + (f i).toNat) 0 := by
  have eq : List.ofFn f = (List.finRange n).map f := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  rw [decode, eq, List.foldl_map]

end CertiFFI.Math.BigEndian
end
