/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformWalk

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false

/-- Truncating a run of one bits keeps the lower bits set. -/
private theorem ones (a b : Nat) (h : a ≤ b) :
    (2 ^ b - 1) % 2 ^ a = 2 ^ a - 1 := by
  have small := Nat.mod_lt (2 ^ b - 1) (Nat.two_pow_pos a)
  have zero : ((2 ^ b - 1) % 2 ^ a + 1) % 2 ^ a = 0 := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.two_pow_pos b),
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)]
  by_cases lt : (2 ^ b - 1) % 2 ^ a + 1 < 2 ^ a
  · rw [Nat.mod_eq_of_lt lt] at zero
    omega
  · omega

/-- A fetch can check more address bits under TBID. Every descriptor
it actually reads also occurs on the corresponding data read path. -/
theorem data_reads {s : State} {c : Cfg} {acc : Access} {va : BitVec 64} {a : Nat}
    (rd : a ∈ (translate c (memOf s) acc va).reads) :
    a ∈ (translate c (memOf s) ⟨false, true, false, true⟩ va).reads := by
  let data : Access := ⟨false, true, false, true⟩
  change a ∈ (translate c (memOf s) data va).reads
  unfold translate at rd ⊢
  split at rd
  · cases rd
  rename_i walked
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at walked
  have valid : c.vaOutOfRange data va = false := by
    have top : c.addrTop data ≤ c.addrTop acc := by
      simp only [Cfg.addrTop, data, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> omega
    have more := walked.1.2
    unfold Cfg.vaOutOfRange at more ⊢
    dsimp only at more ⊢
    split
    · rfl
    rename_i width
    rw [ite_eq_right (show ¬ c.addrTop acc < c.iaBits by omega)] at more
    have bound : c.addrTop data + 1 - c.iaBits ≤ c.addrTop acc + 1 - c.iaBits := by omega
    unfold field at more ⊢
    rw [← Nat.mod_mod_of_dvd (va.toNat >>> c.iaBits) (Nat.pow_dvd_pow 2 bound)]
    cases sign : upperHalf va <;>
      simp only [sign, Bool.false_eq_true, ↓reduceIte, bne_eq_false_iff_eq] at more ⊢
    · rw [more, Nat.zero_mod]
    · rw [more, ones _ _ bound]
  simp only [walked.1.1, valid, walked.2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases h : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} with
  | mk rs w =>
    rw [h] at rd
    cases w <;> exact rd

/-- Covers unsuccessful fetches too. No permission or leaf residency follows. -/
theorem fetch_backed {s : State} (ram : DataMemoryBacked s) (rx : BitVec 64 → Prop) :
    FetchBackedOn rx s := by
  intro va _ c cfg d rd
  exact ram.walkBacked va c cfg ⟨false, true, false, true⟩ rfl d (data_reads rd)

theorem walks_of_ram {s : State} (ram : DataMemoryBacked s) (base : BitVec 64) :
    FetchBacked base s :=
  EntryPlatform.walksAt (fun _ _ => trivial) (fetch_backed ram (fun _ => True))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
