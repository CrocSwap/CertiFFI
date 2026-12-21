/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Math.BigEndian
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Layout

/-! RFC6979 reduces the message by decoding a scalar and serializing
its canonical value. The overflow indicator is immaterial to this join. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Reduction
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Spec.Secp256k1
open CertiFFI.Math KernelLayout
set_option autoImplicit false

def octets (b : Bytes 32) := Vector.ofFn fun i : Fin 32 => (byte b i).toBitVec

theorem decode_list (b : Bytes 32) :
    Drbg.decode b = BigEndian.decode b.val.data.toList := by
  rw [Drbg.decode, BigEndian.decode, Array.foldl_toList]

theorem decode_vector (b : Bytes 32) :
    (List.finRange 32).foldl (fun x i => x * 256 + ((octets b)[i.val]'i.isLt).toNat) 0 =
      Drbg.decode b := by
  have h : List.ofFn (byte b) = b.val.data.toList := by
    apply List.ext_getElem
    · rw [List.length_ofFn, Array.length_toList]
      exact b.property.symm
    · intro i hi hi'
      rw [List.getElem_ofFn, Array.getElem_toList]
      rfl
  rw [decode_list, ← h, BigEndian.fold_indices]
  simp only [octets, Vector.getElem_ofFn]
  rfl

theorem encode_decode (b : Bytes 32) : Drbg.encode (Drbg.decode b) = b := by
  apply bytes_ext
  intro i
  unfold byte Drbg.encode
  rw [Sha.buffer_get, decode_list]
  have len : b.val.data.toList.length = 32 := by rw [Array.length_toList]; exact b.property
  have step := BigEndian.byte_at b.val.data.toList i.val (by omega)
  rw [Array.getElem_toList] at step
  simp only [len] at step
  exact step

theorem scalar_calls (msg out : Bytes 32) (r : Nat)
    (fromBytes : r = Drbg.decode msg % Words.scalarModulus.toNat)
    (toBytes : Drbg.decode out = r % Words.scalarModulus.toNat) :
    out = Drbg.reduceMsg msg := by
  rw [fromBytes, Nat.mod_mod] at toBytes
  rw [Drbg.reduceMsg, ← toBytes, encode_decode]

theorem scalar_vector_calls (msg out : Bytes 32) (r : Nat)
    (fromBytes : r = (List.finRange 32).foldl
      (fun x i => x * 256 + ((octets msg)[i.val]'i.isLt).toNat) 0 % Words.scalarModulus.toNat)
    (toBytes : (List.finRange 32).foldl
      (fun x i => x * 256 + ((octets out)[i.val]'i.isLt).toNat) 0 = r % Words.scalarModulus.toNat) :
    out = Drbg.reduceMsg msg := by
  rw [decode_vector] at fromBytes toBytes
  exact scalar_calls msg out r fromBytes toBytes

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Reduction
end
