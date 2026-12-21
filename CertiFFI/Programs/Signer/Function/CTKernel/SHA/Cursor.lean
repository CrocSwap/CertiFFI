/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
public import CertiFFI.Card.Walk.ByteResult

/-! Common byte-loop invariant for copy and masked copy. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false

structure Access (E : Env) (s₀ : State) (src dst : BitVec 64) (n : Nat) : Prop where
  low : src.toNat + n ≤ 2 ^ 55
  normal : ∀ i, i < n → IsaWitness.Release.Export.ReadReadyView.NormalLeaf
    (seeReset s₀) (src + BitVec.ofNat 64 i)
  write : ∀ i, i < n → WriteOK E s₀ (dst + BitVec.ofNat 64 i) 1
  safe : ∀ i j : Fin n, i.val < j.val →
    src + BitVec.ofNat 64 j.val ≠ dst + BitVec.ofNat 64 i.val

structure Cursor (src dst : BitVec 64) {n : Nat} (b : Bytes n) (mask : UInt8) (k : Nat)
    (v : Walk.Bytes) (p q count : BitVec 64) : Prop where
  progress : Progress v src dst b mask k
  source : p = src + BitVec.ofNat 64 k
  target : q = dst + BitVec.ofNat 64 k
  remaining : (count.setWidth 32).toNat + k = n

variable {E : Env} {s₀ : State} {src dst : BitVec 64} {n k : Nat} {b : Bytes n}
  {mask : UInt8} {v : Walk.Bytes} {p q count : BitVec 64}

theorem Cursor.beginLoop (buf : Buffer v src b) (dst : BitVec 64) (mask : UInt8)
    (counted : (count.setWidth 32).toNat = n) :
    Cursor src dst b mask 0 v src dst count :=
  ⟨start buf dst mask, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, counted⟩

theorem Cursor.access (h : Cursor src dst b mask k v p q count)
    (a : Access E s₀ src dst n) (hk : k < n) :
    ReadOK s₀ v p 1 (byte b ⟨k,hk⟩).toBitVec ∧ WriteOK E s₀ q 1 := by
  rw [h.source, h.target]
  refine ⟨⟨?_, ?_, ?_⟩, a.write k hk⟩
  · intro j hj
    have e : j = 0 := by omega
    subst j
    simpa using h.progress.unread ⟨k,hk⟩ (Nat.le_refl _)
  · intro j hj
    have e : j = 0 := by omega
    subst j
    simpa using a.normal k hk
  · have := a.low
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem Cursor.advance (h : Cursor src dst b mask k v p q count)
    (a : Access E s₀ src dst n) (hk : k < n) :
    Cursor src dst b mask (k+1)
      (put v q ((byte b ⟨k,hk⟩).toBitVec ^^^ mask.toBitVec))
      (p+1#64) (q+1#64) (BitVec.ofNat 64 (n-(k+1))) := by
  have := a.low
  have cnt := h.remaining
  rw [h.target, h.source]
  refine ⟨step h.progress hk (by omega) (a.safe ⟨k,hk⟩), ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
end
