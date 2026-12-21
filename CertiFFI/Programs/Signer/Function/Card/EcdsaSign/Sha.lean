/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Rfc6979Statements

/-! D2907. Integer model of SHA-256 for the signing card. The definitions
follow Secp256k1/SHA256Core.lean at b7a52e84, using a schedule prefix and
round count in place of the unrolled equations. The constants belong to
the algorithm and do not depend on a particular executable. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Sha
set_option autoImplicit false

def initial : Sha256State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

theorem constants_size : constants.size = 64 := rfl

def ror (x n : UInt32) := (x >>> n) ||| (x <<< (32 - n))
def sigma0 (x : UInt32) := ror x 7 ^^^ ror x 18 ^^^ (x >>> 3)
def sigma1 (x : UInt32) := ror x 17 ^^^ ror x 19 ^^^ (x >>> 10)
def sum0 (x : UInt32) := ror x 2 ^^^ ror x 13 ^^^ ror x 22
def sum1 (x : UInt32) := ror x 6 ^^^ ror x 11 ^^^ ror x 25
def choose (x y z : UInt32) := (x &&& y) ^^^ ((~~~x) &&& z)
def majority (x y z : UInt32) := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def readBE (b : Bytes 64) (i : Fin 16) : UInt32 :=
  let j := 4 * i.val
  have h := b.property
  (b.val[j]'(by omega)).toUInt32 <<< 24 |||
    (b.val[j+1]'(by omega)).toUInt32 <<< 16 |||
    (b.val[j+2]'(by omega)).toUInt32 <<< 8 |||
    (b.val[j+3]'(by omega)).toUInt32

/-- The four arguments are words at distances 16, 15, 7 and 2. -/
def extend (a b c d : UInt32) := sigma1 d + c + sigma0 b + a

theorem extend_left (a b c d : UInt32) :
    a + sigma0 b + c + sigma1 d = extend a b c d := by
  unfold extend
  rw [UInt32.add_comm _ (sigma1 d), UInt32.add_comm _ c, UInt32.add_comm a (sigma0 b)]
  simp only [UInt32.add_assoc]

/-- The schedule starts with the sixteen big-endian input words. Each
subsequent word reads only positions already constructed. -/
def schedule (b : Bytes 64) : (n : Nat) → Vector UInt32 (16 + n)
  | 0 => Vector.ofFn (readBE b)
  | n+1 =>
    let w := schedule b n
    w.push (extend w[n] w[n+1] w[n+9] w[n+14])

theorem schedule_prefix (b : Bytes 64) {i n m : Nat} (hi : i < 16 + n) (hn : n ≤ m) :
    (schedule b m)[i]'(Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hn _)) =
    (schedule b n)[i] := by
  induction hn with
  | refl => rfl
  | @step m le ih =>
    have lt : i < 16 + m := Nat.lt_of_lt_of_le hi (Nat.add_le_add_left le _)
    rw [schedule, Vector.getElem_push_lt lt, ih]

theorem schedule_first (b : Bytes 64) (i : Fin 16) :
    (schedule b 48)[i.val] = readBE b i := by
  rw [schedule_prefix b (n := 0) i.isLt (by decide), schedule, Vector.getElem_ofFn]

theorem schedule_next (b : Bytes 64) (n : Nat) (hn : n < 48) :
    (schedule b 48)[16+n] =
      extend (schedule b n)[n] (schedule b n)[n+1] (schedule b n)[n+9] (schedule b n)[n+14] := by
  rw [schedule_prefix b (n := n+1) (by omega) hn, schedule, Vector.getElem_push_eq]

/-- The full schedule satisfies the four-word recurrence in the order
used by the kernel. -/
theorem schedule_recurrence (b : Bytes 64) (n : Nat) (hn : n < 48) :
    let w := schedule b 48
    w[n+16] = w[n] + sigma0 w[n+1] + w[n+9] + sigma1 w[n+14] := by
  dsimp only
  have le : n ≤ 48 := Nat.le_of_lt hn
  have idx : n + 16 = 16 + n := Nat.add_comm _ _
  simp only [idx, schedule_next b n hn, extend_left,
    schedule_prefix b (i := n) (by omega) le,
    schedule_prefix b (i := n+1) (by omega) le,
    schedule_prefix b (i := n+9) (by omega) le,
    schedule_prefix b (i := n+14) (by omega) le]

def round (s : Sha256State) (k w : UInt32) : Sha256State :=
  let t1 := s.h7 + sum1 s.h4 + choose s.h4 s.h5 s.h6 + k + w
  let t2 := sum0 s.h0 + majority s.h0 s.h1 s.h2
  ⟨t1 + t2, s.h0, s.h1, s.h2, s.h3 + t1, s.h4, s.h5, s.h6⟩

def rounds (s : Sha256State) (w : Vector UInt32 64) : (n : Nat) → n ≤ 64 → Sha256State
  | 0, _ => s
  | n+1, h => round (rounds s w n (by omega)) (constants[n]'(by rw [constants_size]; omega)) w[n]

def feed (s t : Sha256State) : Sha256State :=
  ⟨s.h0 + t.h0, s.h1 + t.h1, s.h2 + t.h2, s.h3 + t.h3,
    s.h4 + t.h4, s.h5 + t.h5, s.h6 + t.h6, s.h7 + t.h7⟩

def compress (s : Sha256State) (b : Bytes 64) : Sha256State :=
  feed s (rounds s (schedule b 48) 64 (Nat.le_refl _))

def buffer (n : Nat) (f : Fin n → UInt8) : Bytes n :=
  ⟨ByteArray.mk (Array.ofFn f), by simp [ByteArray.size]⟩

def stateWord (s : Sha256State) (i : Nat) : UInt32 :=
  match i with
  | 0 => s.h0
  | 1 => s.h1
  | 2 => s.h2
  | 3 => s.h3
  | 4 => s.h4
  | 5 => s.h5
  | 6 => s.h6
  | _ => s.h7

def toBytes (s : Sha256State) : Bytes 32 :=
  buffer 32 fun i =>
    (stateWord s (i.val / 4) >>> (24 - 8 * (i.val % 4)).toUInt32).toUInt8

/-- The number of blocks after the 1 bit, zero padding and 64-bit length.
The byte digest model is used on messages shorter than 2^61 bytes. -/
def blocks (n : Nat) := (n + 72) / 64

theorem blocks_split (n : Nat) : blocks n = n / 64 + if n % 64 < 56 then 1 else 2 := by
  unfold blocks
  split <;> omega

theorem padding_size (n : Nat) :
    n + 1 + (119 - n % 64) % 64 + 8 = 64 * blocks n := by
  rw [blocks_split]
  split <;> omega

def padded (m : ByteArray) (j : Nat) : UInt8 :=
  if h : j < m.size then m[j]
  else if j = m.size then 0x80
  else if j < 64 * blocks m.size - 8 then 0
  else ((m.size.toUInt64 * 8) >>> ((63 - j % 64) * 8).toUInt64).toUInt8

def block (m : ByteArray) (i : Nat) : Bytes 64 :=
  buffer 64 fun j => padded m (64 * i + j.val)

theorem full_block (m : ByteArray) (i : Nat) (hi : i < m.size / 64) (j : Fin 64) :
    padded m (64 * i + j.val) = m[64 * i + j.val]'(by omega) := by
  unfold padded
  rw [dite_eq_left (by omega)]

def chain (m : ByteArray) : Nat → Sha256State
  | 0 => initial
  | i+1 => compress (chain m i) (block m i)

def hash (m : ByteArray) : Bytes 32 := toBytes (chain m (blocks m.size))

def pad (key : ByteArray) (mask : UInt8) : Bytes 64 :=
  buffer 64 fun i => (if h : i.val < key.size then key[i.val] else 0) ^^^ mask

def hmac (key msg : ByteArray) : Bytes 32 :=
  let k := if key.size > 64 then (hash key).val else key
  hash ((pad k 0x5c).val ++ (hash ((pad k 0x36).val ++ msg)).val)

theorem hmac32 (key : Bytes 32) (msg : ByteArray) :
    hmac key.val msg =
      hash ((pad key.val 0x5c).val ++ (hash ((pad key.val 0x36).val ++ msg)).val) := by
  simp [hmac, key.property]

/-- For the four public message lengths, the inner digest takes one
pad block followed by one, two or three message blocks. The outer
digest always takes one pad block and one more block. -/
theorem hmac_blocks (key : Bytes 32) (msg : ByteArray)
    (h : msg.size = 32 ∨ msg.size = 33 ∨ msg.size = 97 ∨ msg.size = 129) :
    blocks ((pad key.val 0x36).val ++ msg).size = 2 + msg.size / 64 ∧
    blocks ((pad key.val 0x5c).val ++ (hash ((pad key.val 0x36).val ++ msg)).val).size = 2 := by
  simp only [ByteArray.size_append, (pad key.val 0x36).property,
    (pad key.val 0x5c).property, (hash ((pad key.val 0x36).val ++ msg)).property, blocks]
  rcases h with h | h | h | h <;> rw [h] <;> decide

end CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Sha
end
