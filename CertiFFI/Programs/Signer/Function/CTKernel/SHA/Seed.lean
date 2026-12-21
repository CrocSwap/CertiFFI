/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Retry
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Reduction

/-! Inputs to the RFC6979 HMAC calls in the walker byte view. The
separator follows V. The optional payload starts after the reduced
message and is never required for the shorter input. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Seed
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
set_option autoImplicit false

def Segment (v : Walk.Bytes) (a : BitVec 64) (m : ByteArray) : Prop :=
  ∀ i, ∀ h : i < m.size, v (a + BitVec.ofNat 64 i) = some (m[i]'h).toBitVec

variable {v : Walk.Bytes} {a : BitVec 64} {m t : ByteArray}

theorem segment {n : Nat} {b : Bytes n} (h : Buffer v a b) : Segment v a b.val := by
  intro i hi
  exact h ⟨i, by rw [b.property] at hi; exact hi⟩

theorem Segment.append (h : Segment v a m) (ht : Segment v (a + BitVec.ofNat 64 m.size) t) :
    Segment v a (m ++ t) := by
  intro i hi
  by_cases left : i < m.size
  · rw [ByteArray.getElem_append_left left]
    exact h i left
  · rw [ByteArray.getElem_append_right (by omega)]
    have right := ht (i-m.size) (by rw [ByteArray.size_append] at hi; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)] at right
    exact right

theorem Segment.push (h : Segment v a m) {tag : UInt8}
    (ht : v (a + BitVec.ofNat 64 m.size) = some tag.toBitVec) :
    Segment v a (m.push tag) := by
  intro i hi
  change v (a + BitVec.ofNat 64 i) = some ((m.data.push tag)[i]'hi).toBitVec
  by_cases left : i < m.size
  · rw [Array.getElem_push_lt left]
    exact h i left
  · have eq : i = m.data.size := by
      rw [ByteArray.size_push] at hi
      change i = m.size
      omega
    subst i
    rw [Array.getElem_push_eq]
    exact ht

theorem retry (s : Rfc6979State) (hv : Buffer v a s.v) (hz : v (a + 32#64) = some 0#8) :
    Segment v a (s.v.val.push 0 ++ ByteArray.empty) := by
  rw [ByteArray.append_empty]
  apply (segment hv).push
  rw [s.v.property]
  exact hz

open CertiFFI.Programs.Signer.Spec.Secp256k1 in
theorem init_message (s : Rfc6979State) (tag : UInt8) (msg key : Bytes 32)
    (data : Option (Bytes 32))
    (hv : Buffer v a s.v) (ht : v (a + 32#64) = some tag.toBitVec)
    (hk : Buffer v (a + 33#64) key)
    (out : Bytes 32) (r : Nat)
    (fromBytes : r = Drbg.decode msg % Words.scalarModulus.toNat)
    (toBytes : Drbg.decode out = r % Words.scalarModulus.toNat)
    (hm : Buffer v (a + 65#64) out)
    (hd : ∀ d, data = some d → Buffer v (a + 97#64) d) :
    let input := s.v.val.push tag ++ Drbg.seed msg key data none
    Segment v a input ∧ input.size = if data.isSome then 129 else 97 := by
  rw [Reduction.scalar_calls msg out r fromBytes toBytes] at hm
  dsimp only
  constructor
  · have head : Segment v a (s.v.val.push tag) := by
      apply (segment hv).push
      rw [s.v.property]
      exact ht
    apply head.append
    rw [ByteArray.size_push, s.v.property]
    have body : Segment v (a + 33#64) (key.val ++ (Drbg.reduceMsg msg).val) := by
      apply (segment hk).append
      rw [key.property, BitVec.add_assoc]
      exact segment hm
    cases data with
    | none => simpa only [Drbg.seed, ByteArray.append_empty] using body
    | some d =>
      simp only [Drbg.seed, ByteArray.append_empty]
      apply body.append
      rw [ByteArray.size_append, key.property, (Drbg.reduceMsg msg).property, BitVec.add_assoc]
      exact segment (hd d rfl)
  · rw [ByteArray.size_append, ByteArray.size_push, s.v.property, Drbg.init_lengths]
    split <;> rfl

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Seed
end
