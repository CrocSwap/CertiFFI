/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Native
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac

/-! Reversing and storing eight state words produces the inner or outer digest. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout
set_option autoImplicit false

def digestWords (s : Sha256State) : View := fun i => Walk.revWord (stateView s i)

theorem digest_slice (s : Sha256State) (i j : Nat) (hi : i < 8) (hj : j < 4) :
    (byte (Sha.toBytes s) ⟨4 * i + j, by omega⟩).toBitVec =
      (digestWords s i).extractLsb' (8 * j) 8 := by
  have eq : Sha.reverseLane ⟨4 * i + j, by omega⟩ =
      (⟨4 * i + (3-j), by omega⟩ : Fin 32) := by
    apply Fin.ext
    simp only [Sha.reverseLane]
    omega
  unfold digestWords
  rw [Sha.digest_byte, eq, Walk.revWord_byte _ _ hj, native_slice _ _ _ hi (by omega)]

variable {v : Walk.Bytes} {addr : BitVec 64} {s : Sha256State}

theorem digest_iff :
    Buffer v addr (Sha.toBytes s) ↔ Walk.WordPrefix v addr 8 (digestWords s) := by
  constructor
  · intro h i hi j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← digest_slice s i j hi hj]
    exact h ⟨4 * i + j, by omega⟩
  · intro h k
    have eq : k = (⟨4 * (k.val / 4) + k.val % 4, by omega⟩ : Fin 32) := Fin.ext (by simp; omega)
    rw [eq, digest_slice _ _ _ (by omega) (by omega)]
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using
      h (k.val / 4) (by omega) (k.val % 4) (by omega)

def finalState (p : Bytes 64) (m : ByteArray) : Sha256State :=
  Sha.compress (consume m (Sha.compress Sha.initial p) (m.size / 64) (Nat.le_refl _))
    (Sha.buffer 64 (tailByte m))

theorem inner (k : Bytes 32) (m : ByteArray)
    (stores : Walk.WordPrefix v addr 8 (digestWords (finalState (keyBlock k 0x36) m))) :
    Buffer v addr (digest (keyBlock k 0x36) m) :=
  digest_iff.mpr stores

theorem outer (k : Bytes 32) (m : ByteArray) (len : Length m.size)
    (stores : Walk.WordPrefix v addr 8 (digestWords (finalState (keyBlock k 0x5c)
      (digest (keyBlock k 0x36) m).val))) :
    Buffer v addr (Sha.hmac k.val m) := by
  rw [← two_calls k m len]
  exact digest_iff.mpr stores

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
