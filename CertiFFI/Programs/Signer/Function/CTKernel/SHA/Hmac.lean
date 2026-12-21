/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Pad
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Layout

/-! The kernel calls HMAC only on the following public lengths. In this
domain each hash has zero to two full message blocks and exactly one
tail block after the key pad. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open KernelLayout
set_option autoImplicit false

def Length (n : Nat) := n = 32 ∨ n = 33 ∨ n = 97 ∨ n = 129

def keyBlock (key : Bytes 32) (mask : UInt8) : Bytes 64 :=
  Sha.buffer 64 fun i =>
    if h : i.val < 32 then byte key ⟨i.val,h⟩ ^^^ mask else mask

theorem keyBlock_eq (key : Bytes 32) (mask : UInt8) :
    keyBlock key mask = Sha.pad key.val mask := by
  apply bytes_ext
  intro i
  unfold keyBlock
  rw [show ∀ f : Fin 64 → UInt8, byte (Sha.buffer 64 f) i = f i from
    fun f => Sha.buffer_get f i]
  split
  · exact (Sha.pad_key key mask ⟨i.val, by omega⟩).symm
  · have e : i = (⟨32 + (i.val - 32), by omega⟩ : Fin 64) := Fin.ext (by simp; omega)
    exact (Sha.pad_fill key mask ⟨i.val - 32, by omega⟩).symm.trans
      (congrArg (byte (Sha.pad key.val mask)) e.symm)

def full (m : ByteArray) (n : Nat) (hn : n < m.size / 64) : Bytes 64 :=
  Sha.buffer 64 fun i => m[64*n+i.val]'(by omega)

def tailByte (m : ByteArray) (i : Fin 64) : UInt8 :=
  if h : i.val < m.size % 64 then m[64*(m.size / 64)+i.val]'(by omega)
  else if i.val = m.size % 64 then 0x80
  else if i.val < 56 then 0
  else (((64 + m.size).toUInt64 * 8) >>> (56 - 8 * (i.val - 56)).toUInt64).toUInt8

theorem tailByte_eq (m : ByteArray) (h : Length m.size) (i : Fin 64) :
    tailByte m i = Sha.afterPad m (64 * (m.size / 64) + i.val) := by
  have hb := (Sha.one_tail _ h).2.2.1
  unfold tailByte Sha.afterPad
  rw [hb]
  by_cases lt : i.val < m.size % 64
  · rw [dite_eq_left lt, dite_eq_left (by omega)]
  rw [dite_eq_right lt, dite_eq_right (by omega)]
  simp only [show (64 * (m.size / 64) + i.val = m.size) = (i.val = m.size % 64) by
      apply propext; omega,
    show (64 * (m.size / 64) + i.val < 64 * (m.size / 64 + 1) - 8) = (i.val < 56) by
      apply propext; omega]
  by_cases small : i.val < 56
  · simp [small]
  · rw [show (63 - (64 * (m.size / 64) + i.val) % 64) * 8 = 56 - 8 * (i.val - 56) by omega]

def consume (m : ByteArray) (s : Sha256State) : (n : Nat) → n ≤ m.size / 64 → Sha256State
  | 0, _ => s
  | n+1, h => Sha.compress (consume m s n (by omega)) (full m n h)

theorem consume_eq (m : ByteArray) (s : Sha256State) (n : Nat) (h : n ≤ m.size / 64) :
    consume m s n h = Sha.finish s m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [consume, ih, Sha.finish]
    unfold full
    congr 2
    funext i
    rw [Sha.afterPad, dite_eq_left (by omega)]

def digest (p : Bytes 64) (m : ByteArray) : Bytes 32 :=
  let st := consume m (Sha.compress Sha.initial p) (m.size / 64) (Nat.le_refl _)
  Sha.toBytes (Sha.compress st (Sha.buffer 64 (tailByte m)))

theorem digest_eq (p : Bytes 64) (m : ByteArray) (h : Length m.size) :
    digest p m = Sha.hashWithPad p m := by
  unfold digest Sha.hashWithPad
  dsimp only
  rw [consume_eq, (Sha.one_tail _ h).2.2.1, Sha.finish, funext (tailByte_eq m h)]

theorem two_calls (key : Bytes 32) (m : ByteArray) (h : Length m.size) :
    digest (keyBlock key 0x5c) (digest (keyBlock key 0x36) m).val = Sha.hmac key.val m := by
  have inner : Length (digest (keyBlock key 0x36) m).val.size := Or.inl (digest _ _).property
  rw [digest_eq _ _ inner, digest_eq _ m h,
    keyBlock_eq, keyBlock_eq, Sha.hmac_split]

/-- Restricted-domain implementation of both HMAC invocations. -/
def mac (key : Bytes 32) (m : ByteArray) :=
  digest (keyBlock key 0x5c) (digest (keyBlock key 0x36) m).val

def rekey (s : Rfc6979State) (tag : UInt8) (seed : ByteArray) : Rfc6979State :=
  let k := mac s.k (s.v.val.push tag ++ seed)
  ⟨k, mac k s.v.val, false⟩

theorem rekey_eq (s : Rfc6979State) (tag : UInt8) (seed : ByteArray)
    (size : seed.size = 0 ∨ seed.size = 64 ∨ seed.size = 96) :
    rekey s tag seed = Drbg.update s tag seed := by
  have h : Length (s.v.val.push tag ++ seed).size := by
    rw [ByteArray.size_append, ByteArray.size_push, s.v.property]
    unfold Length
    omega
  have hv : Length s.v.val.size := Or.inl s.v.property
  simp only [rekey, mac, two_calls _ _ h, two_calls _ _ hv, Drbg.update]

def initState (seed : ByteArray) : Rfc6979State :=
  let st : Rfc6979State := ⟨Sha.buffer 32 (fun _ => 0), Sha.buffer 32 (fun _ => 1), false⟩
  rekey (rekey st 0 seed) 1 seed

theorem initState_eq (msg key : Bytes 32) (data : Option (Bytes 32)) :
    initState (Drbg.seed msg key data none) = Drbg.start (Drbg.seed msg key data none) := by
  have h : (Drbg.seed msg key data none).size = 0 ∨
      (Drbg.seed msg key data none).size = 64 ∨ (Drbg.seed msg key data none).size = 96 := by
    rw [Drbg.init_lengths]
    split <;> omega
  simp only [initState, rekey_eq _ _ _ h, Drbg.start]

def generate (s : Rfc6979State) : Bytes 32 × Rfc6979State :=
  let t := if s.retry then rekey s 0 ByteArray.empty else s
  let v := mac t.k t.v.val
  (v, ⟨t.k, v, true⟩)

theorem generate_eq (s : Rfc6979State) : generate s = Drbg.next s := by
  have hv (t : Rfc6979State) : mac t.k t.v.val = Sha.hmac t.k.val t.v.val :=
    two_calls t.k t.v.val (Or.inl t.v.property)
  simp only [generate, rekey_eq s 0 ByteArray.empty (Or.inl rfl), hv, Drbg.next]

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
