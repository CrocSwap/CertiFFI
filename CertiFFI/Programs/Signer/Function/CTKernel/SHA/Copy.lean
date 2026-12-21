/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Seed

/-! Byte loops in the HMAC and RFC6979 kernels. A zero mask copies
the payload. For the two HMAC masks the loop initializes only the
first half of the pad. We retain just the unread source suffix, so
a byte read before its own overwrite does not require disjoint buffers. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open KernelLayout
set_option autoImplicit false

variable {v : Walk.Bytes} {src dst : BitVec 64} {n : Nat} {b : Bytes n} {mask : UInt8}

structure Progress (v : Walk.Bytes) (src dst : BitVec 64) {n : Nat}
    (b : Bytes n) (mask : UInt8) (k : Nat) : Prop where
  unread : ∀ i : Fin n, k ≤ i.val →
    v (src + BitVec.ofNat 64 i.val) = some (byte b i).toBitVec
  written : ∀ i : Fin n, i.val < k →
    v (dst + BitVec.ofNat 64 i.val) = some ((byte b i).toBitVec ^^^ mask.toBitVec)

theorem start (h : Buffer v src b) (dst : BitVec 64) (mask : UInt8) :
    Progress v src dst b mask 0 where
  unread i _ := h i
  written i hi := by omega

def put (v : Walk.Bytes) (a : BitVec 64) (d : BitVec 8) :=
  Walk.patch v a 1 (fun _ => d)

theorem put_same (v : Walk.Bytes) (a : BitVec 64) (d : BitVec 8) :
    put v a d a = some d := by simp [put, Walk.patch]

theorem put_other (v : Walk.Bytes) {a q : BitVec 64} (d : BitVec 8) (ne : q ≠ a) :
    put v a d q = v q := by
  have diff : ¬(q - a).toNat < 1 := by bv_omega
  exact ite_eq_right diff

theorem step {k : Nat} (h : Progress v src dst b mask k) (hk : k < n)
    (small : n ≤ 2^64)
    (safe : ∀ i : Fin n, k < i.val → src + BitVec.ofNat 64 i.val ≠ dst + BitVec.ofNat 64 k) :
    Progress (put v (dst + BitVec.ofNat 64 k) ((byte b ⟨k,hk⟩).toBitVec ^^^ mask.toBitVec))
      src dst b mask (k+1) where
  unread i hi := by
    rw [put_other _ _ (safe i hi)]
    exact h.unread i (by omega)
  written i hi := by
    by_cases e : i.val = k
    · subst k
      exact put_same _ _ _
    · have ne : dst + BitVec.ofNat 64 i.val ≠ dst + BitVec.ofNat 64 k := by
        intro eq
        have val := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at val
        omega
      rw [put_other _ _ ne]
      exact h.written i (by omega)

theorem copied (h : Progress v src dst b 0 n) : Buffer v dst b := by
  intro i
  simpa using h.written i i.isLt

theorem key_pad {key : Bytes 32} (h : Progress v src dst key mask 32)
    (fill : ∀ j : Fin 32, v (dst + BitVec.ofNat 64 (32+j.val)) = some mask.toBitVec) :
    Buffer v dst (Hmac.keyBlock key mask) := by
  rw [Hmac.keyBlock_eq]
  intro i
  by_cases lo : i.val < 32
  · let j : Fin 32 := ⟨i.val,lo⟩
    have eq : i = (⟨j.val,by omega⟩ : Fin 64) := rfl
    rw [eq, Sha.pad_key]
    exact h.written j j.isLt
  · let j : Fin 32 := ⟨i.val-32,by omega⟩
    have eq : i = (⟨32+j.val,by omega⟩ : Fin 64) := Fin.ext (by dsimp [j]; omega)
    rw [eq, Sha.pad_fill]
    exact fill j

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
end
