/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.RoundWords

/-! D2907. HMAC starts each SHA invocation with a full 64-byte pad.
The remaining blocks depend on the message and the public prefix length.
Their length field counts the pad even when a second tail block is needed. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Sha
set_option autoImplicit false

theorem blocks_pad (m : ByteArray) (p : Bytes 64) :
    blocks (p.val ++ m).size = blocks m.size + 1 := by
  rw [ByteArray.size_append, p.property]
  unfold blocks
  omega

theorem first_pad (p : Bytes 64) (m : ByteArray) : block (p.val ++ m) 0 = p := by
  apply Subtype.ext
  apply ByteArray.ext_getElem ((block (p.val ++ m) 0).property.trans p.property.symm)
  intro i hi hi'
  have bound : i < 64 := Nat.lt_of_lt_of_le hi' (Nat.le_of_eq p.property)
  have full : 0 < (p.val ++ m).size / 64 := by
    rw [ByteArray.size_append, p.property]
    omega
  exact (buffer_get (fun j : Fin 64 => padded (p.val ++ m) (64 * 0 + j.val))
    ⟨i, bound⟩).trans ((full_block _ 0 full ⟨i, bound⟩).trans (by
      simp only [Nat.mul_zero, Nat.zero_add]
      exact ByteArray.getElem_append_left hi'))

def afterPad (m : ByteArray) (j : Nat) : UInt8 :=
  if h : j < m.size then m[j]
  else if j = m.size then 0x80
  else if j < 64 * blocks m.size - 8 then 0
  else (((64 + m.size).toUInt64 * 8) >>> ((63 - j % 64) * 8).toUInt64).toUInt8

theorem padded_after (p : Bytes 64) (m : ByteArray) (j : Nat) :
    padded (p.val ++ m) (64 + j) = afterPad m j := by
  have size : (p.val ++ m).size = 64 + m.size := by rw [ByteArray.size_append, p.property]
  have last : 64 + j < 64 * blocks (p.val ++ m).size - 8 ↔ j < 64 * blocks m.size - 8 := by
    rw [blocks_pad]
    have positive : 0 < blocks m.size := by unfold blocks; omega
    omega
  by_cases h : j < m.size
  · have h' : 64 + j < (p.val ++ m).size := by omega
    rw [padded, dite_eq_left h', afterPad, dite_eq_left h,
      ByteArray.getElem_append_right (by rw [p.property]; omega)]
    congr 1
    omega
  · have h' : ¬ 64 + j < (p.val ++ m).size := by omega
    rw [padded, dite_eq_right h', afterPad, dite_eq_right h]
    simp only [last]
    simp only [size, Nat.add_right_inj, show (64+j) % 64 = j % 64 by omega]

def finish (s : Sha256State) (m : ByteArray) : Nat → Sha256State
  | 0 => s
  | i+1 => compress (finish s m i) (buffer 64 (fun j => afterPad m (64 * i + j.val)))

theorem chain_pad (p : Bytes 64) (m : ByteArray) (n : Nat) :
    chain (p.val ++ m) (n+1) = finish (compress initial p) m n := by
  induction n with
  | zero => rw [chain, chain, first_pad, finish]
  | succ n ih =>
    rw [chain, ih, finish]
    unfold block
    congr 2
    funext j
    rw [show 64 * (n+1) + j.val = 64 + (64 * n + j.val) by omega, padded_after]

def hashWithPad (p : Bytes 64) (m : ByteArray) : Bytes 32 :=
  toBytes (finish (compress initial p) m (blocks m.size))

theorem hash_pad (p : Bytes 64) (m : ByteArray) :
    hash (p.val ++ m) = hashWithPad p m := by
  rw [hash, blocks_pad, chain_pad, hashWithPad]

theorem hmac_split (key : Bytes 32) (m : ByteArray) :
    hmac key.val m =
    hashWithPad (pad key.val 0x5c) (hashWithPad (pad key.val 0x36) m).val := by
  rw [hmac32, hash_pad, hash_pad]

end CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Sha
end
