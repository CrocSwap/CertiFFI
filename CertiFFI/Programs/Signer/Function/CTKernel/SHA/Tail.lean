/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac

/-! One final HMAC block from the remaining bytes, marker, zeros and length. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout
set_option autoImplicit false

def rest (m : ByteArray) : Bytes (m.size % 64) :=
  Sha.buffer _ fun i => m[64 * (m.size / 64) + i.val]'(by omega)

theorem rest_read {m : ByteArray} {v : Walk.Bytes} {a : BitVec 64}
    (h : Buffer v a (⟨m,rfl⟩ : Bytes m.size)) :
    Buffer v (a + BitVec.ofNat 64 (64 * (m.size / 64))) (rest m) := by
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold rest
  rw [show ∀ f : Fin (m.size % 64) → UInt8, byte (Sha.buffer _ f) i = f i from
    fun f => Sha.buffer_get f i]
  exact h ⟨64 * (m.size / 64) + i.val, by omega⟩

theorem bounds {n : Nat} (h : Length n) :
    0 < n % 64 ∧ n % 64 < 56 ∧ n / 64 ≤ 2 := by
  unfold Length at h
  omega

/-- The final two bytes are the only possibly nonzero length bytes
for these messages, including the 64-byte key pad. -/
def lengthByte (n j : Nat) : BitVec 8 :=
  if j < 6 then 0
  else if j = 6 then (BitVec.ofNat 64 (8 * n + 512)).extractLsb' 8 8
  else (BitVec.ofNat 64 (8 * n)).extractLsb' 0 8

theorem length_eq {n : Nat} (h : Length n) (j : Fin 8) :
    lengthByte n j.val =
      ((((64+n).toUInt64 * 8) >>> (56 - 8 * j.val).toUInt64).toUInt8).toBitVec := by
  revert j
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

variable {m : ByteArray} {v : Walk.Bytes} {a : BitVec 64}

structure Filled (m : ByteArray) (v : Walk.Bytes) (a : BitVec 64) : Prop where
  data : Buffer v a (rest m)
  marker : v (a + BitVec.ofNat 64 (m.size % 64)) = some 128#8
  zeros : ∀ i, m.size % 64 < i → i < 56 → v (a + BitVec.ofNat 64 i) = some 0#8

theorem mark (len : Length m.size) (data : Buffer v a (rest m))
    (zeros : ∀ i, m.size % 64 ≤ i → i < 56 → v (a + BitVec.ofNat 64 i) = some 0#8) :
    Filled m (Copy.put v (a + BitVec.ofNat 64 (m.size % 64)) 128#8) a := by
  have := (bounds len).2.1
  refine ⟨?_, Copy.put_same .., ?_⟩
  · intro i
    rw [Copy.put_other _ _ (by bv_omega)]
    exact data i
  · intro i hi bound
    rw [Copy.put_other _ _ (by bv_omega)]
    exact zeros i (by omega) bound

theorem filled_before (h : Filled m v a) (i : Fin 64) (hi : i.val < 56) :
    v (a + BitVec.ofNat 64 i.val) = some (tailByte m i).toBitVec := by
  unfold tailByte
  by_cases lt : i.val < m.size % 64
  · rw [dite_eq_left lt]
    have data := h.data ⟨i.val,lt⟩
    unfold rest at data
    rw [show ∀ f : Fin (m.size % 64) → UInt8, byte (Sha.buffer _ f) ⟨i.val,lt⟩ = f ⟨i.val,lt⟩
      from fun f => Sha.buffer_get f _] at data
    exact data
  rw [dite_eq_right lt]
  by_cases eq : i.val = m.size % 64
  · rw [ite_eq_left eq, eq]
    exact h.marker
  · rw [ite_eq_right eq, ite_eq_left hi]
    exact h.zeros _ (by omega) hi

theorem finishBlock {w : Walk.Bytes} (h : Filled m v a) (len : Length m.size)
    (before : ∀ i, i < 56 → w (a + BitVec.ofNat 64 i) = v (a + BitVec.ofNat 64 i))
    (last : ∀ j : Fin 8, w (a + BitVec.ofNat 64 (56+j.val)) = some (lengthByte m.size j.val)) :
    Buffer w a (Sha.buffer 64 (tailByte m)) := by
  intro i
  rw [show byte (Sha.buffer 64 (tailByte m)) i = tailByte m i from Sha.buffer_get _ i]
  by_cases hi : i.val < 56
  · rw [before _ hi]
    exact filled_before h i hi
  have small := (bounds len).2.1
  unfold tailByte
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hi]
  have hl := last ⟨i.val - 56, by omega⟩
  rw [length_eq len] at hl
  simpa only [show 56 + (i.val - 56) = i.val by omega] using hl

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
