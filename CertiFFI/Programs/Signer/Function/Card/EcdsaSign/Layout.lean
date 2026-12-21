/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Adapter
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.RoundWords

/-! D2907. The generator's C state is V followed by K and a little-endian
32-bit retry flag. The specification's field order is K, V, retry.
Only the four flag bytes are public here. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.EcdsaSign
namespace KernelLayout
set_option autoImplicit false

def byte {n : Nat} (b : Bytes n) (i : Fin n) : UInt8 :=
  b.val[i.val]'(by rw [b.property]; exact i.isLt)

theorem bytes_ext {n : Nat} {x y : Bytes n} (h : ∀ i, byte x i = byte y i) : x = y := by
  apply Subtype.ext
  apply ByteArray.ext_getElem (x.property.trans y.property.symm)
  intro i hi _
  exact h ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_of_eq x.property)⟩

end KernelLayout
open KernelLayout

namespace Drbg

def flag (r : Bool) (j : Fin 4) : UInt8 :=
  if j.val = 0 ∧ r then 1 else 0

def pack (s : Rfc6979State) : Bytes 68 :=
  Sha.buffer 68 fun i =>
    if h : i.val < 32 then byte s.v ⟨i.val,h⟩
    else if h' : i.val < 64 then byte s.k ⟨i.val-32, by omega⟩
    else flag s.retry ⟨i.val-64, by omega⟩

theorem pack_v (s : Rfc6979State) (i : Fin 32) :
    byte (pack s) ⟨i.val, by omega⟩ = byte s.v i := by
  unfold byte pack
  rw [Sha.buffer_get]
  simp [i.isLt, byte]

theorem pack_k (s : Rfc6979State) (i : Fin 32) :
    byte (pack s) ⟨32 + i.val, by omega⟩ = byte s.k i := by
  unfold byte pack
  rw [Sha.buffer_get]
  simp [show ¬ 32 + i.val < 32 by omega, show 32 + i.val < 64 by omega, byte]

theorem pack_retry (s : Rfc6979State) (i : Fin 4) :
    byte (pack s) ⟨64 + i.val, by omega⟩ = flag s.retry i := by
  unfold byte pack
  rw [Sha.buffer_get]
  simp [show ¬ 64 + i.val < 32 by omega, show ¬ 64 + i.val < 64 by omega]

/-- The two indexed runs agree on the complete retry word. This does
not assume the supplied key, message or auxiliary data are equal. -/
theorem retry_word (msg key msg' key' : Bytes 32) (d d' : Option (Bytes 32))
    (c : UInt32) (i : Fin 4) :
    byte (pack (atAttempt msg key d c)) ⟨64 + i.val, by omega⟩ =
    byte (pack (atAttempt msg' key' d' c)) ⟨64 + i.val, by omega⟩ := by
  rw [pack_retry, pack_retry, same_retry msg key msg' key' d d' c]

theorem pack_injective {s t : Rfc6979State} (h : pack s = pack t) : s = t := by
  have hv : s.v = t.v := by
    apply bytes_ext
    intro i
    rw [← pack_v, ← pack_v t, h]
  have hk : s.k = t.k := by
    apply bytes_ext
    intro i
    rw [← pack_k, ← pack_k t, h]
  have hf : flag s.retry 0 = flag t.retry 0 := by rw [← pack_retry, ← pack_retry t, h]
  have hr : s.retry = t.retry := by
    cases a : s.retry <;> cases b : t.retry <;> simp [a,b,flag] at hf ⊢
  cases s
  cases t
  simp_all

/-- Reading the updated state at the caller's next attempt cannot
exchange the two 32-byte fields. -/
theorem state_ready {s : Rfc6979State} {msg key : Bytes 32} {d : Option (Bytes 32)}
    {c : UInt32} (hc : c.toNat < 2^32-1) (h : pack s = pack (atAttempt msg key d c)) :
    (next s).1 = model.rfcNonce msg key c d none ∧
    pack (next s).2 = pack (atAttempt msg key d (c+1)) := by
  rw [pack_injective h]
  have succ : (c+1).toNat = c.toNat + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
  refine ⟨(candidate msg key d c).symm, ?_⟩
  unfold atAttempt
  rw [succ, advance]

theorem next_output (s : Rfc6979State) (i : Fin 32) :
    byte (pack (next s).2) ⟨i.val, by omega⟩ = byte (next s).1 i := by
  rw [pack_v, (next_state s).2]

end Drbg

namespace Sha

/-- Eight words in little-endian memory, as distinct from the digest
serialized in network byte order. -/
def nativeState (s : Sha256State) : Bytes 32 :=
  Sha.buffer 32 fun i =>
    (Sha.stateWord s (i.val / 4) >>> (8 * (i.val % 4)).toUInt32).toUInt8

def reverseLane (i : Fin 32) : Fin 32 :=
  ⟨4 * (i.val / 4) + (3 - i.val % 4), by omega⟩

theorem reverse_twice (i : Fin 32) : reverseLane (reverseLane i) = i := by
  apply Fin.ext
  simp only [reverseLane]
  omega

theorem native_byte (s : Sha256State) (i : Fin 32) :
    byte (nativeState s) i =
      (Sha.stateWord s (i.val / 4) >>> (8 * (i.val % 4)).toUInt32).toUInt8 :=
  Sha.buffer_get _ i

theorem digest_byte (s : Sha256State) (i : Fin 32) :
    byte (Sha.toBytes s) i = byte (nativeState s) (reverseLane i) := by
  have q : (reverseLane i).val / 4 = i.val / 4 := by simp only [reverseLane]; omega
  have r : 8 * ((reverseLane i).val % 4) = 24 - 8 * (i.val % 4) := by
    simp only [reverseLane]
    omega
  rw [native_byte, q, r]
  exact Sha.toBytes_get s i

theorem serialize (s : Sha256State) :
    Sha.buffer 32 (fun i => byte (nativeState s) (reverseLane i)) = Sha.toBytes s := by
  apply bytes_ext
  intro i
  rw [digest_byte]
  exact Sha.buffer_get _ i

theorem pad_key (key : Bytes 32) (mask : UInt8) (i : Fin 32) :
    byte (pad key.val mask) ⟨i.val, by omega⟩ = byte key i ^^^ mask := by
  unfold byte pad
  rw [buffer_get]
  simp [show i.val < key.val.size by rw [key.property]; exact i.isLt]

theorem pad_fill (key : Bytes 32) (mask : UInt8) (i : Fin 32) :
    byte (pad key.val mask) ⟨32 + i.val, by omega⟩ = mask := by
  unfold byte pad
  rw [buffer_get]
  simp [show ¬ 32 + i.val < key.val.size by rw [key.property]; omega]

/-- The four public inner lengths and the outer length of 32 never
need a second tail block. This does not constrain arbitrary HMAC callers. -/
theorem one_tail (len : Nat) (h : len = 32 ∨ len = 33 ∨ len = 97 ∨ len = 129) :
    0 < len % 64 ∧ len % 64 < 56 ∧ blocks len = len / 64 + 1 ∧
    (64 + len) * 8 < 2^64 := by
  rw [blocks_split]
  rcases h with h | h | h | h <;> rw [h] <;> decide

end Sha

end CertiFFI.Programs.Signer.Function.Card.EcdsaSign
end
