/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Tail
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac

/-! The HMAC full-block loop advances the state and the message cursor together. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout
set_option autoImplicit false

variable {v : Walk.Bytes} {addr state : BitVec 64} {m : ByteArray} {s : Sha256State}
  {n : Nat}

theorem full_read (h : Buffer v addr (⟨m,rfl⟩ : Bytes m.size)) (hn : n < m.size / 64) :
    Buffer v (addr + BitVec.ofNat 64 (64 * n)) (full m n hn) := by
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold full
  rw [show ∀ f : Fin 64 → UInt8, byte (Sha.buffer 64 f) i = f i from
    fun f => Sha.buffer_get f i]
  exact h ⟨64 * n + i.val, by omega⟩

structure Stream (v : Walk.Bytes) (addr state : BitVec 64) (m : ByteArray) (s : Sha256State)
    (n : Nat) (cursor : BitVec 64) (remaining : BitVec 32) : Prop where
  bound : n ≤ m.size / 64
  message : Buffer v addr (⟨m,rfl⟩ : Bytes m.size)
  chaining : Buffer v state (Sha.nativeState (consume m s n bound))
  source : cursor = addr + BitVec.ofNat 64 (64 * n)
  count : remaining.toNat + 64 * n = m.size

variable {p : BitVec 64} {r : BitVec 32}

theorem Stream.start (input : Buffer v addr (⟨m,rfl⟩ : Bytes m.size))
    (init : Buffer v state (Sha.nativeState s)) (count : r.toNat = m.size) :
    Stream v addr state m s 0 addr r := by
  exact ⟨Nat.zero_le _, input, init, (BitVec.add_zero _).symm, count⟩

theorem Stream.more (h : Stream v addr state m s n p r) :
    64 ≤ r.toNat ↔ n < m.size / 64 := by
  have := h.count
  omega

theorem Stream.block (h : Stream v addr state m s n p r) (more : 64 ≤ r.toNat) :
    Buffer v p (full m n (h.more.mp more)) := by
  have read := full_read h.message (h.more.mp more)
  rw [← h.source] at read
  exact read

theorem Stream.advance {w : Walk.Bytes} (h : Stream v addr state m s n p r)
    (more : 64 ≤ r.toNat)
    (same : ∀ i, i < m.size → w (addr + BitVec.ofNat 64 i) = v (addr + BitVec.ofNat 64 i))
    (result : Buffer w state (Sha.nativeState
      (Sha.compress (consume m s n h.bound) (full m n (h.more.mp more))))) :
    Stream w addr state m s (n+1) (p + 64#64) (r - 64#32) := by
  refine ⟨h.more.mp more, fun i => (same _ i.isLt).trans (h.message i), result, ?_, ?_⟩
  · rw [h.source, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · have := h.count
    rw [BitVec.toNat_sub, show (64#32).toNat = 64 by decide]
    omega

theorem Stream.finish (h : Stream v addr state m s n p r) (last : r.toNat < 64) :
    Buffer v p (rest m) ∧ r.toNat = m.size % 64 ∧
      Buffer v state (Sha.nativeState (consume m s (m.size / 64) (Nat.le_refl _))) := by
  have := h.count
  have he : n = m.size / 64 := by omega
  subst n
  rw [h.source]
  exact ⟨rest_read h.message, by omega, h.chaining⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
