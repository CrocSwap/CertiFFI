/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.ByteMapDefs
/-!
# `Release.TwoRun.CalleeSummary.ByteMap`: byte maps, little-endian fields, and the EL0 mirror

The runtime heap relations (ported from lean-runtime's LNSym `read_mem_bytes` relations, D2309)
are stated over a total byte map `m : BitVec 64 → BitVec 8`. A field of `n` bytes at `a` holds
`v` when byte `j` of `v` (little-endian) is at `a + j` (`Field`): the shape of the kit's
`KitMem.store_readback`. `Mirrors s m F` ties a byte map to a state: every address in `F` reads
`m`'s byte in the kit's EL0 view (`el0ReadByte?`).
-/
public section
open IsaWitness.Std IsaWitness.Std.Translate

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
set_option autoImplicit false

/-- A field determines its value. -/
theorem field_unique {m : ByteMap} {a : BitVec 64} {n : Nat} {v w : BitVec (n * 8)}
    (hv : Field m a n v) (hw : Field m a n w) : v = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < n := by
    have : i < n * 8 := hi
    omega
  have h := (hv (i / 8) hj).symm.trans (hw (i / 8) hj)
  have hb := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) h
  simp only [BitVec.getLsbD_extractLsb'] at hb
  have hlt : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : 8 * (i / 8) + i % 8 = i := by omega
  simpa [hlt, he] using hb

theorem getLsbD_readLE (m : ByteMap) (n : Nat) : ∀ (a : BitVec 64) (i : Nat),
    (readLE m a n).getLsbD i =
      (decide (i < n * 8) && (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  induction n with
  | zero => intro a i; simp [readLE]
  | succ n ih =>
    intro a i
    simp only [readLE, BitVec.getLsbD_cast, BitVec.append_eq, BitVec.getLsbD_append]
    by_cases hi : i < 8
    · have h0 : i / 8 = 0 := Nat.div_eq_of_lt hi
      have hm : i % 8 = i := Nat.mod_eq_of_lt hi
      simp [hi, h0, hm, show i < (n + 1) * 8 by omega]
    · simp only [hi, ↓reduceIte, ih]
      have hd : i / 8 = (i - 8) / 8 + 1 := by omega
      have hm : i % 8 = (i - 8) % 8 := by omega
      have ha : a + 1#64 + BitVec.ofNat 64 ((i - 8) / 8) = a + BitVec.ofNat 64 (i / 8) := by
        rw [hd, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [ha, hm]
      congr 1
      simp only [decide_eq_decide]
      omega

/-- `readLE` is the field's value. -/
theorem field_readLE (m : ByteMap) (a : BitVec 64) (n : Nat) : Field m a n (readLE m a n) := by
  intro j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', getLsbD_readLE]
  have hd : (8 * j + i) / 8 = j := by omega
  have hm : (8 * j + i) % 8 = i := by omega
  simp [hi, hd, hm, show 8 * j + i < n * 8 by omega]

/-- A field's value is `readLE`. -/
theorem readLE_of_field {m : ByteMap} {a : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (h : Field m a n v) : readLE m a n = v :=
  field_unique (field_readLE m a n) h

/-- A field is kept by a byte map that agrees on its bytes. -/
theorem field_congr {m m' : ByteMap} {a : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (h : Field m a n v) (hk : ∀ j < n, m' (a + BitVec.ofNat 64 j) = m (a + BitVec.ofNat 64 j)) :
    Field m' a n v :=
  fun j hj => (hk j hj).trans (h j hj)

/-- `readLE` depends only on the `n` bytes it reads. -/
theorem readLE_congr {m m' : ByteMap} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, m' (a + BitVec.ofNat 64 j) = m (a + BitVec.ofNat 64 j)) :
    readLE m' a n = readLE m a n :=
  readLE_of_field (field_congr (field_readLE m a n) h)

theorem toNat_add_ofNat {a : BitVec 64} {j : Nat} (h : a.toNat + j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

/-- A written byte reads back. -/
theorem writeLE_in (m : ByteMap) (a : BitVec 64) (n : Nat) (v : BitVec (n * 8)) {j : Nat}
    (hj : j < n) (hn : a.toNat + n ≤ 2 ^ 64) :
    writeLE m a n v (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hx := toNat_add_ofNat (a := a) (j := j) (by omega)
  simp only [writeLE, hx]
  split
  · congr 2
    omega
  · exfalso
    omega

/-- A byte outside the written range is kept. -/
theorem writeLE_out (m : ByteMap) (a : BitVec 64) (n : Nat) (v : BitVec (n * 8)) {x : BitVec 64}
    (hx : x.toNat < a.toNat ∨ a.toNat + n ≤ x.toNat) : writeLE m a n v x = m x := by
  simp only [writeLE]
  split
  · exfalso
    omega
  · rfl

/-- Read after write, nonwrapping (lean-runtime `Support.read_after_write`). -/
theorem readLE_writeLE (m : ByteMap) (a : BitVec 64) (n : Nat) (v : BitVec (n * 8))
    (hn : a.toNat + n ≤ 2 ^ 64) : readLE (writeLE m a n v) a n = v :=
  readLE_of_field fun _ hj => writeLE_in m a n v hj hn

/-- A write to a disjoint nonwrapping region keeps a read (lean-runtime `Support.read_disjoint`). -/
theorem readLE_writeLE_disjoint (m : ByteMap) (ra wa : BitVec 64) (rn wn : Nat)
    (v : BitVec (wn * 8)) (hr : ra.toNat + rn ≤ 2 ^ 64)
    (hs : ra.toNat + rn ≤ wa.toNat ∨ wa.toNat + wn ≤ ra.toNat) :
    readLE (writeLE m wa wn v) ra rn = readLE m ra rn := by
  apply readLE_congr
  intro j hj
  apply writeLE_out
  have hx := toNat_add_ofNat (a := ra) (j := j) (by omega)
  omega

/-- Slicing a read agrees with slicing its value (lean-runtime `Support.read_slice`). -/
theorem readLE_slice (m : ByteMap) (total count offset : Nat) (a : BitVec 64)
    (hs : offset + count ≤ total) :
    readLE m (a + BitVec.ofNat 64 offset) count =
      (readLE m a total).extractLsb' (offset * 8) (count * 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_readLE, BitVec.getLsbD_extractLsb', getLsbD_readLE]
  have hd : (offset * 8 + i) / 8 = offset + i / 8 := by omega
  have hm : (offset * 8 + i) % 8 = i % 8 := by omega
  simp only [hd, hm, hi, show offset * 8 + i < total * 8 by omega, decide_true, Bool.true_and]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A mirror is kept when the EL0 view is kept on `F`. -/
theorem mirrors_of_view {s t : State} {m : ByteMap} {F : BitVec 64 → Prop}
    (h : Mirrors s m F) (hk : ∀ x, F x → el0ReadByte? t x = el0ReadByte? s x) : Mirrors t m F :=
  fun x hx => (hk x hx).trans (h x hx)

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
