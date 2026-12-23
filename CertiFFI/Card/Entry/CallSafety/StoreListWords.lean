/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Versions

/-! A word list describes consecutive little-endian lanes on one snapshot.
The element width and the stride in bytes share the same parameter. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.StoreLoop
open CertiFFI.Card.Walk (Bytes)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false

def Words (U : Bytes) (dst : BitVec 64) (k : Nat) (xs : List (BitVec (k * 8))) : Prop :=
  ∀ i < xs.length, wordView U (dst + BitVec.ofNat 64 (k * i)) k (xs[i]?.getD 0)

def WordOutput (V U : Bytes) (dst : BitVec 64) (k n : Nat)
    (ys : List (BitVec (k * 8))) : Prop :=
  ys.length = n ∧ Words U dst k ys ∧ Effect V U dst (k * n)

variable {V U : Bytes} {dst : BitVec 64} {k n i : Nat} {xs ys : List (BitVec (k * 8))}

theorem Words.get (h : Words U dst k xs) (hi : i < xs.length) :
    wordView U (dst + BitVec.ofNat 64 (k * i)) k xs[i] := by
  simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using h i hi

/-- A frame for just the updated word suffices to keep all other lanes. -/
theorem Words.set (h : Words V dst k xs) (low : dst.toNat + k * xs.length ≤ 2^55)
    (hi : i < xs.length) {x : BitVec (k * 8)}
    (write : wordView U (dst + BitVec.ofNat 64 (k * i)) k x)
    (frame : Effect V U (dst + BitVec.ofNat 64 (k * i)) k) :
    Words U dst k (xs.set i x) := by
  intro j hj
  rw [List.length_set] at hj
  by_cases e : i = j
  · subst j
    rw [List.getElem?_set_self hi, Option.getD_some]
    exact write
  rw [List.getElem?_set_ne e]
  apply View.carry (h j hj)
  apply frame.keep
  have fit {a b : Nat} (lt : a < b) : k * a + k ≤ k * b := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left k (show a + 1 ≤ b from lt)
  have bound {l : Nat} (hl : l < xs.length) :
      (dst + BitVec.ofNat 64 (k * l)).toNat = dst.toNat + k * l := by
    have := fit hl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k * l < 2^64), Nat.mod_eq_of_lt (by omega)]
  have fitI := fit hi
  have fitJ := fit hj
  intro l hl
  rw [BitVec.toNat_sub, bound hi, BitVec.toNat_add, bound hj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : l < 2^64),
    Nat.mod_eq_of_lt (by omega : dst.toNat + k * j + l < 2^64)]
  rcases Nat.lt_or_gt_of_ne e with lt | gt
  · have := fit lt
    omega
  · have := fit gt
    omega

theorem Words.start (h : Words V dst k xs) (len : xs.length = n) :
    WordOutput V V dst k n xs :=
  ⟨len, h, fun _ _ => rfl⟩

/-- Compose stores in execution order, even if the same lane is written twice. -/
theorem WordOutput.set {T : Bytes} (h : WordOutput V U dst k n xs)
    (low : dst.toNat + k * n ≤ 2^55) (hi : i < n) {x : BitVec (k * 8)}
    (write : wordView T (dst + BitVec.ofNat 64 (k * i)) k x)
    (frame : Effect U T (dst + BitVec.ofNat 64 (k * i)) k) :
    WordOutput V T dst k n (xs.set i x) := by
  obtain ⟨len, view, old⟩ := h
  subst n
  refine ⟨List.length_set, view.set low hi write frame, ?_⟩
  intro q hq
  refine (frame q ?_).trans (old q hq)
  have fit : k * i + k ≤ k * xs.length := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left k (show i + 1 ≤ xs.length from hi)
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k * i < 2^64)]
  omega

/-- Transport the modeled list only after the last store and the length check. -/
theorem WordOutput.ofWords (len : xs.length = n) (view : Words U dst k xs)
    (frame : Effect V U dst (k * n)) (eq : xs = ys) : WordOutput V U dst k n ys := by
  subst ys
  exact ⟨len, view, frame⟩

end CertiFFI.Card.Entry.CallSafety.StoreLoop
end
