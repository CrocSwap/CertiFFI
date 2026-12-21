/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Native

/-! Views of the same attempt buffer at the status check, verification
call, and final 65-byte copy. No alignment of the payload is required. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign KernelLayout
open CertiFFI.Card
set_option autoImplicit false

theorem byte_get {n : Nat} (b : Bytes n) (i : Fin n) : b.val.get! i.val = byte b i := by
  rcases b with ⟨⟨arr⟩, rfl⟩
  exact getElem!_pos arr i.val i.isLt

theorem zero_byte {n : Nat} (i : Fin n) : byte (zeroBytes n) i = 0 := by
  simp [byte, zeroBytes, ByteArray.getElem_eq_getElem_data]

theorem mask_byte (ok : Bool) (b : Bytes 65) (i : Fin 65) :
    (byte (maskBytes ok b) i).toBitVec =
      (byte b i).toBitVec &&& (if ok then 255#8 else 0#8) := by
  cases ok <;> simp [maskBytes, zero_byte]
  exact BitVec.and_allOnes.symm

variable {v : Walk.Bytes} {p : BitVec 64}

theorem status {res : Bytes 66} (h : SHA.Buffer v p res) :
    v p = some (res.val.get! 0).toBitVec := by
  have eq := h 0
  rw [show res.val.get! 0 = byte res 0 from byte_get res 0]
  simpa using eq

theorem payload {res : Bytes 66} (h : SHA.Buffer v p res) :
    SHA.Buffer v (p + 1#64) (payload65Of66 res) := by
  intro i
  rw [BitVec.add_assoc, show 1#64 + BitVec.ofNat 64 i.val =
    BitVec.ofNat 64 (1 + i.val) from (BitVec.ofNat_add 1 i.val).symm]
  rw [h ⟨1 + i.val, by omega⟩]
  simp only [byte, payload65Of66, ByteArray.getElem_extract]

theorem signature {out : Bytes 65} (h : SHA.Buffer v p out) :
    SHA.Buffer v p (sig64Of65 out) := by
  intro i
  rw [h ⟨i.val, by omega⟩]
  simp only [byte, sig64Of65, ByteArray.getElem_extract, Nat.zero_add]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
