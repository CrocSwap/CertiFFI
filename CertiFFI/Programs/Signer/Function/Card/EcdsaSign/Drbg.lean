/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Sha

/-! RFC6979 for the signing kernel. Secrets are byte buffers. Only lengths,
the extra-input tag, the attempt index and the retry flag select paths.
The loop law concerns returning executions of the UInt32 loop in
Secp256k1/Hash.lean at b7a52e84. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Drbg
open CertiFFI.Programs.Signer.Spec.Secp256k1
set_option autoImplicit false

def decode (b : Bytes 32) : Nat := b.val.data.foldl (fun x y => x * 256 + y.toNat) 0

def encode (x : Nat) : Bytes 32 :=
  Sha.buffer 32 (fun i => (x >>> (8 * (31 - i.val))).toUInt8)

def reduceMsg (b : Bytes 32) : Bytes 32 :=
  encode (decode b % Words.scalarModulus.toNat)

def update (s : Rfc6979State) (tag : UInt8) (seed : ByteArray) : Rfc6979State :=
  let k := Sha.hmac s.k.val (s.v.val.push tag ++ seed)
  ⟨k, Sha.hmac k.val s.v.val, false⟩

def start (seed : ByteArray) : Rfc6979State :=
  let s : Rfc6979State := ⟨Sha.buffer 32 (fun _ => 0), Sha.buffer 32 (fun _ => 1), false⟩
  update (update s 0 seed) 1 seed

def next (s : Rfc6979State) : Bytes 32 × Rfc6979State :=
  let t := if s.retry then update s 0 ByteArray.empty else s
  let v := Sha.hmac t.k.val t.v.val
  (v, ⟨t.k, v, true⟩)

theorem next_state (s : Rfc6979State) :
    (next s).2.retry = true ∧ (next s).1 = (next s).2.v := ⟨rfl,rfl⟩

def advance (s : Rfc6979State) : Nat → Rfc6979State
  | 0 => s
  | n+1 => (next (advance s n)).2

theorem advance_succ (s : Rfc6979State) (n : Nat) :
    advance s (n+1) = advance (next s).2 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance, ih]; rfl

/-- A total extension for the E1 interface. At the maximal target the
postincrement loop cannot return. A maximal starting index wraps to zero. -/
def loop (s : Rfc6979State) (target index : UInt32) : Bytes 32 :=
  let count := if index.toNat = 2^32-1 then target.toNat + 1 else target.toNat - index.toNat
  (next (advance s count)).1

inductive Returns (target : UInt32) : Rfc6979State → UInt32 → Bytes 32 → Prop
  | last {s i} : ¬ i + 1 ≤ target → Returns target s i (next s).1
  | more {s i out} : i + 1 ≤ target → Returns target (next s).2 (i+1) out →
      Returns target s i out

theorem result {c s i out} (h : Returns c s i out) :
    c.toNat < 2^32-1 ∧ out = loop s c i := by
  induction h with
  | @last s i stop =>
    simp only [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_one] at stop
    have hn : i.toNat ≠ 2^32-1 := by omega
    have hzero : c.toNat - i.toNat = 0 := by omega
    exact ⟨by omega, by simp only [loop, ite_eq_right hn, hzero, advance]⟩
  | @more s i out go _ ih =>
    refine ⟨ih.1, ih.2.trans ?_⟩
    have hc := ih.1
    simp only [UInt32.le_iff_toNat_le] at go
    have small : (i+1).toNat ≠ 2^32-1 := by omega
    have count : (if i.toNat = 2^32-1 then c.toNat + 1 else c.toNat - i.toNat) =
        c.toNat - (i+1).toNat + 1 := by
      simp only [UInt32.toNat_add, UInt32.toNat_one] at go ⊢
      have bound := i.toNat_lt
      split <;> omega
    simp only [loop, ite_eq_right small, count, advance_succ]

/-- Every reachable index through a non-maximal public target produces
a finite derivation. This only concerns the pure candidate loop. -/
theorem returns_of_lt (c : UInt32) (hc : c.toNat < 2^32-1)
    (s : Rfc6979State) (i : UInt32) (hi : i ≤ c) :
    Returns c s i (loop s c i) := by
  suffices ∃ out, Returns c s i out by
    obtain ⟨out, run⟩ := this
    exact (result run).2 ▸ run
  generalize hd : c.toNat - i.toNat = n
  induction n generalizing i s with
  | zero =>
    refine ⟨_, .last ?_⟩
    simp only [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_one] at hi ⊢
    omega
  | succ n ih =>
    have go : i + 1 ≤ c := by
      simp only [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_one] at hi ⊢
      omega
    have diff : c.toNat - (i+1).toNat = n := by
      simp only [UInt32.toNat_add, UInt32.toNat_one]
      omega
    obtain ⟨out, run⟩ := ih (next s).2 (i+1) go diff
    exact ⟨out, .more go run⟩

theorem no_max (s : Rfc6979State) (i : UInt32) (out : Bytes 32) :
    ¬ Returns 0xffffffff s i out := by
  intro h
  exact (by decide : ¬ (0xffffffff : UInt32).toNat < 2^32-1) (result h).1

def seed (msg key : Bytes 32) (data : Option (Bytes 32)) (alg : Option (Bytes 16)) :=
  let extra := match data with | none => ByteArray.empty | some b => b.val
  let domain := match alg with | none => ByteArray.empty | some b => b.val
  key.val ++ (reduceMsg msg).val ++ extra ++ domain

theorem init_lengths (msg key : Bytes 32) (data : Option (Bytes 32)) :
    (seed msg key data none).size = if data.isSome then 96 else 64 := by
  cases data with
  | none => simp [seed, key.property, (reduceMsg msg).property]
  | some b => simp [seed, key.property, (reduceMsg msg).property, b.property]

def model : Rfc6979Spec where
  shaInitial := Sha.initial
  stateToBytes := Sha.toBytes
  compress := Sha.compress
  sha256 := Sha.hash
  hmac := Sha.hmac
  reduceMsg := reduceMsg
  rfcStart := start
  rfcNext := next
  rfcNonceLoop := loop
  rfcNonce := fun msg key counter data alg => loop (start (seed msg key data alg)) counter 0
  rfcNonce_eq := by intros; rfl

theorem candidate (msg key : Bytes 32) (data : Option (Bytes 32)) (c : UInt32) :
    model.rfcNonce msg key c data none =
      (next (advance (start (seed msg key data none)) c.toNat)).1 := by
  simp only [model, loop, UInt32.toNat_zero, Nat.sub_zero]
  rfl

/-- Option B selects the protocol without an algorithm tag. -/
theorem optionB (msg key : Bytes 32) (data : Option (Bytes 32)) (c : UInt32)
    (hc : c.toNat < 2^32-1) :
    Returns c (start (seed msg key data none)) 0 (model.rfcNonce msg key c data none) :=
  returns_of_lt c hc _ 0 (by simp [UInt32.le_iff_toNat_le])

end CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Drbg
end
