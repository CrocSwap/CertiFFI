/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StoreLoop

/-! Byte fills with a descending count. The count is the number of
unwritten bytes. The zero case has no preceding store obligation. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.StoreLoop
open CertiFFI.Card.Walk (Bytes patch)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false

structure Fill (V U : Bytes) (dst : BitVec 64) (n i : Nat) (value : BitVec 8) : Prop where
  low : dst.toNat + n ≤ 2 ^ 55
  bound : i ≤ n
  untouched : SameOn V U dst i
  written : ∀ j, i ≤ j → j < n → U (dst + BitVec.ofNat 64 j) = some value
  effect : Effect V U dst n

variable {V U : Bytes} {dst : BitVec 64} {n i : Nat} {value : BitVec 8}

theorem Fill.start (hd : dst.toNat + n ≤ 2 ^ 55) : Fill V V dst n n value :=
  ⟨hd, Nat.le_refl _, SameOn.refl _ _ _, fun _ _ _ => by omega, fun _ _ => rfl⟩

theorem Fill.suffix (h : Fill V U dst n i value) :
    View U (dst + BitVec.ofNat 64 i) (n - i) (fun _ => value) := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.written _ (by omega) (by omega)

theorem Fill.done (h : Fill V U dst n 0 value) : View U dst n (fun _ => value) :=
  fun j hj => h.written j (Nat.zero_le _) hj

private theorem keepByte (h : Fill V U dst n (i+1) value)
    (g : Nat → BitVec 8) {j : Nat} (hj : j < n) (ne : j ≠ i) :
    patch U (dst + BitVec.ofNat 64 i) 1 g (dst + BitVec.ofNat 64 j) =
      U (dst + BitVec.ofNat 64 j) := by
  have low := h.low
  have bound := h.bound
  apply Effect.ofPatch
  rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : i < 2^64)]
  omega

theorem Fill.step (h : Fill V U dst n (i+1) value) (g : Nat → BitVec 8) (eq : g 0 = value) :
    Fill V (patch U (dst + BitVec.ofNat 64 i) 1 g) dst n i value := by
  have low := h.low
  have hi := h.bound
  refine ⟨low, by omega, ?_, ?_, ?_⟩
  · intro j hj
    exact (keepByte h g (by omega : j < n) (by omega)).trans (h.untouched j (by omega))
  · intro j hj hn
    by_cases e : j = i
    · subst j
      simp [patch, eq]
    · exact (keepByte h g hn e).trans (h.written j (by omega) hn)
  · intro q hq
    refine (Effect.ofPatch _ _ _ _ q ?_).trans (h.effect q hq)
    rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64)]
    omega

/-- The forward form uses the same processed-prefix rule as copying. -/
theorem Progress.fill (h : Progress V U dst i (fun _ => some value))
    (hi : i < n) (low : dst.toNat + n ≤ 2 ^ 55)
    (g : Nat → BitVec 8) (eq : g 0 = value) :
    Progress V (Walk.patch U (dst + BitVec.ofNat 64 i) 1 g) dst (i+1) (fun _ => some value) := by
  refine h.patch (by omega) g ?_
  intro j hj
  have : j = 0 := by omega
  subst j
  exact congrArg some eq.symm

end CertiFFI.Card.Entry.CallSafety.StoreLoop
end
