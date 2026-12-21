/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Native
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac

/-! The retry protocol in the walker's byte view. Only the final word
selects the optional update. Its store leaves both payloads unchanged. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Retry
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open KernelLayout
set_option autoImplicit false

def word (r : Bool) : BitVec 32 := if r then 1#32 else 0#32

theorem skip (r : Bool) : (word r == 0#32) = !r := by cases r <;> rfl

theorem word_byte (r : Bool) (i : Fin 4) :
    (word r).extractLsb' (8 * i.val) 8 = (Drbg.flag r i).toBitVec := by
  obtain ⟨i,hi⟩ := i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> cases r <;> rfl

variable {v : Walk.Bytes} {a : BitVec 64} {s : Rfc6979State}

def WordAt (v : Walk.Bytes) (a : BitVec 64) (r : Bool) : Prop :=
  ∀ j, j < 4 → v (a + 64#64 + BitVec.ofNat 64 j) =
    some ((word r).extractLsb' (8 * j) 8)

theorem split_state :
    Buffer v a (Drbg.pack s) ↔
    Buffer v a s.v ∧ Buffer v (a + 32#64) s.k ∧ WordAt v a s.retry := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun j hj => ?_⟩
    · rw [← Drbg.pack_v s i]
      exact h ⟨i.val, by omega⟩
    · rw [← Drbg.pack_k s i, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h ⟨32 + i.val, by omega⟩
    · rw [word_byte _ ⟨j,hj⟩, ← Drbg.pack_retry s, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h ⟨64 + j, by omega⟩
  · rintro ⟨hv,hk,hr⟩ i
    by_cases first : i.val < 32
    · exact (hv ⟨i.val,first⟩).trans
        (congrArg (fun b : UInt8 => some b.toBitVec) (Drbg.pack_v s ⟨i.val,first⟩).symm)
    by_cases second : i.val < 64
    · let j : Fin 32 := ⟨i.val-32, by omega⟩
      have e : i = (⟨32+j.val, by omega⟩ : Fin 68) := Fin.ext (by dsimp [j]; omega)
      rw [e, Drbg.pack_k, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact hk j
    · let j : Fin 4 := ⟨i.val-64, by omega⟩
      have e : i = (⟨64+j.val, by omega⟩ : Fin 68) := Fin.ext (by dsimp [j]; omega)
      rw [e, Drbg.pack_retry, ← word_byte, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact hr j.val j.isLt

def setFlag (v : Walk.Bytes) (a : BitVec 64) (r : Bool) : Walk.Bytes :=
  Walk.patch v (a + 64#64) 4 (fun i => (word r).extractLsb' (8 * i) 8)

theorem publish (hv : Buffer v a s.v) (hk : Buffer v (a + 32#64) s.k) :
    Buffer (setFlag v a s.retry) a (Drbg.pack s) := by
  rw [split_state]
  refine ⟨fun i => ?_, fun i => ?_, fun j hj => ?_⟩
  · have sep : ¬(a + BitVec.ofNat 64 i.val - (a + 64#64)).toNat < 4 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    unfold setFlag Walk.patch
    rw [ite_eq_right sep, hv i]
  · have sep : ¬(a + 32#64 + BitVec.ofNat 64 i.val - (a + 64#64)).toNat < 4 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    unfold setFlag Walk.patch
    rw [ite_eq_right sep, hk i]
  · have off : (a + 64#64 + BitVec.ofNat 64 j - (a + 64#64)).toNat = j := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    unfold setFlag Walk.patch
    rw [off, ite_eq_left hj]

theorem publish_next (s : Rfc6979State)
    (hv : Buffer v a (Hmac.generate s).1)
    (hk : Buffer v (a + 32#64) (Hmac.generate s).2.k) :
    Buffer (setFlag v a true) a (Drbg.pack (Drbg.next s).2) := by
  rw [Hmac.generate_eq, (Drbg.next_state s).2] at hv
  rw [Hmac.generate_eq] at hk
  exact publish (s := (Drbg.next s).2) hv hk

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Retry
end
