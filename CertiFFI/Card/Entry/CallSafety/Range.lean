/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Init

/-! Signed affine byte offsets relative to a common root. Counts are exclusive.
Arithmetic is over mathematical integers until a checked conversion to a machine
address. A layout or caller must separately establish the root and its grants. -/

@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Range
set_option autoImplicit false

structure Slice where
  off : Int
  stride : Int
  size : Nat
deriving Repr, DecidableEq

namespace Slice

def start (s : Slice) (i : Nat) : Int := s.off + s.stride * i
def offset (s : Slice) (i : Nat) : Nat := (s.start i).toNat
def addr (s : Slice) (base : BitVec 64) (i : Nat) :=
  base + BitVec.ofInt 64 (s.start i)

/-- An empty access must still have a valid cursor in the closed span. -/
def fits (s : Slice) (cap count : Nat) : Bool :=
  decide (count = 0 ∨ (0 ≤ s.off ∧ s.off + s.size ≤ cap ∧
    0 ≤ s.start (count - 1) ∧ s.start (count - 1) + s.size ≤ cap))

def aligned (s : Slice) (base : Int) (width count : Nat) : Bool :=
  decide (count = 0 ∨ (0 < width ∧ (base + s.off) % width = 0 ∧
    (count = 1 ∨ s.stride % width = 0)))

variable (s : Slice) {cap count i width : Nat} {base : BitVec 64}

theorem fits_iff : s.fits cap count = true ↔
    ∀ j < count, 0 ≤ s.start j ∧ s.start j + s.size ≤ cap := by
  rw [fits, decide_eq_true_eq]
  constructor
  · intro h j hj
    have lo : (0 : Int) ≤ j := by omega
    have hi : (j : Int) ≤ ↑(count - 1) := by omega
    unfold start at *
    by_cases pos : 0 ≤ s.stride
    · have l := Int.mul_le_mul_of_nonneg_left lo pos
      have u := Int.mul_le_mul_of_nonneg_left hi pos
      rw [Int.mul_zero] at l
      omega
    · have neg : s.stride ≤ 0 := by omega
      have l := Int.mul_le_mul_of_nonpos_left neg hi
      have u := Int.mul_le_mul_of_nonpos_left neg lo
      rw [Int.mul_zero] at u
      omega
  · intro h
    by_cases z : count = 0
    · exact .inl z
    have a := h 0 (by omega)
    simp only [start, Int.natCast_zero, Int.mul_zero, Int.add_zero] at a
    exact .inr ⟨a.1,a.2,h _ (Nat.sub_lt (by omega) (by decide : 0 < 1))⟩

theorem bound (h : s.fits cap count = true) (hi : i < count) :
    s.offset i + s.size ≤ cap := by
  have := (s.fits_iff.mp h) i hi
  unfold offset
  omega

theorem address (h : s.fits cap count = true) (hi : i < count) :
    s.addr base i = base + BitVec.ofNat 64 (s.offset i) := by
  have pos := (s.fits_iff.mp h i hi).1
  rw [addr, offset, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg pos]

theorem aligned_iff {root : Int} : s.aligned root width count = true ↔
    ∀ j < count, 0 < width ∧ (root + s.start j) % width = 0 := by
  rw [aligned, decide_eq_true_eq]
  constructor
  · intro h j hj
    rcases h with z | ⟨w,a,b⟩
    · omega
    refine ⟨w,?_⟩
    rcases b with one | step
    · have : j = 0 := by omega
      simpa [this,start] using a
    · rw [start, ← Int.add_assoc]
      exact Int.emod_eq_zero_of_dvd (Int.dvd_add (Int.dvd_of_emod_eq_zero a)
        (Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero step)))
  · intro h
    by_cases z : count = 0
    · exact .inl z
    have a := h 0 (by omega)
    simp [start] at a
    refine .inr ⟨a.1,a.2,?_⟩
    by_cases one : count = 1
    · exact .inl one
    have b := (h 1 (by omega)).2
    simp only [start, Int.natCast_one, Int.mul_one, ← Int.add_assoc] at b
    have d := Int.dvd_sub (Int.dvd_of_emod_eq_zero b) (Int.dvd_of_emod_eq_zero a.2)
    rw [show root + s.off + s.stride - (root + s.off) = s.stride by omega] at d
    exact .inr (Int.emod_eq_zero_of_dvd d)

/-- For a constant address the check at index zero covers an arbitrary
number of visits. Requiring a valid single use prevents a zero trip count
from justifying any later access. -/
theorem fits_constant {s : Slice} (fixed : s.stride = 0)
    (one : s.fits cap 1 = true) : s.fits cap count = true := by
  apply s.fits_iff.mpr
  intro j _
  simpa only [start, fixed, Int.zero_mul] using s.fits_iff.mp one 0 (by decide)

theorem aligned_constant {s : Slice} {root : Int} (fixed : s.stride = 0)
    (one : s.aligned root width 1 = true) : s.aligned root width count = true := by
  apply s.aligned_iff.mpr
  intro j _
  simpa only [start, fixed, Int.zero_mul] using s.aligned_iff.mp one 0 (by decide)

/-- For a nondecreasing difference, only the first value above the open
lower endpoint can witness overlap. Signed division is Euclidean. -/
def skips (d step lo hi : Int) (count : Nat) : Bool :=
  let j := max 0 ((lo - d) / step + 1)
  decide (count = 0 ∨ if step = 0 then d ≤ lo ∨ hi ≤ d
    else (count : Int) ≤ j ∨ hi ≤ d + j * step)

private theorem skips_iff {d step lo hi : Int} (hs : 0 ≤ step) :
    skips d step lo hi count = true ↔
      ∀ k < count, d + k * step ≤ lo ∨ hi ≤ d + k * step := by
  simp only [skips, decide_eq_true_eq]
  by_cases zero : step = 0
  · simp only [zero, ite_true, Int.mul_zero, Int.add_zero]
    constructor
    · intro h k hk
      exact h.resolve_left (by omega)
    · intro h
      by_cases c : count = 0
      · exact .inl c
      exact .inr (h 0 (by omega))
  rw [ite_eq_right zero]
  have pos : 0 < step := by omega
  let j := max 0 ((lo - d) / step + 1)
  have nonneg : 0 ≤ j := by unfold j; omega
  constructor
  · intro h k hk
    by_cases early : d + k * step ≤ lo
    · exact .inl early
    have crossed := (Int.ediv_lt_iff_lt_mul pos).mpr
      (show lo - d < k * step by omega)
    have le : j ≤ k := by unfold j; omega
    have mono := Int.mul_le_mul_of_nonneg_right le hs
    change count = 0 ∨ (count : Int) ≤ j ∨ hi ≤ d + j * step at h
    omega
  · intro h
    by_cases last : (count : Int) ≤ j
    · exact .inr (.inl last)
    have past : (lo - d) / step < j := by unfold j; omega
    have first := (Int.ediv_lt_iff_lt_mul pos).mp past
    have arrive := h j.toNat (by omega)
    rw [Int.toNat_of_nonneg nonneg] at arrive
    exact .inr (.inr (show hi ≤ d + j * step by omega))

/-- Compare the two slices at the *same* iteration. Cross-iteration
comparisons require a distinct proof or an enclosing static slice. -/
def apart (t : Slice) (count : Nat) : Bool :=
  if s.size = 0 ∨ t.size = 0 then true
  else if t.stride ≤ s.stride then
    skips (s.off - t.off) (s.stride - t.stride) (-s.size : Int) t.size count
  else
    skips (t.off - s.off) (t.stride - s.stride) (-t.size : Int) s.size count

variable {t : Slice}

theorem apart_iff : s.apart t count = true ↔
    ∀ k < count, s.size = 0 ∨ t.size = 0 ∨
      s.start k + s.size ≤ t.start k ∨ t.start k + t.size ≤ s.start k := by
  unfold apart
  split
  · rename_i empty
    constructor
    · intro _ k _
      omega
    · intro _
      rfl
  · rename_i live
    split
    · rw [skips_iff (step := s.stride - t.stride) (by omega)]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro _
      rw [Int.mul_comm (k : Int), Int.sub_mul]
      unfold start
      omega
    · rw [skips_iff (step := t.stride - s.stride) (by omega)]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro _
      rw [Int.mul_comm (k : Int), Int.sub_mul]
      unfold start
      omega

theorem separate (h : s.apart t count = true) (hi : i < count) :
    s.size = 0 ∨ t.size = 0 ∨ s.start i + s.size ≤ t.start i ∨
      t.start i + t.size ≤ s.start i :=
  s.apart_iff.mp h i hi

/-- The exclusive end may reach the modulus, but a materialized start
itself must stay representable, including a one-past cursor. -/
theorem addr_nat (h : s.fits cap count = true) (hi : i < count)
    (hw : base.toNat + s.offset i < 2 ^ 64) :
    (s.addr base i).toNat = base.toNat + s.offset i := by
  rw [s.address h hi, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : s.offset i < 2 ^ 64), Nat.mod_eq_of_lt hw]

theorem alignment (h : s.fits cap count = true) (hi : i < count)
    (hw : base.toNat + s.offset i < 2 ^ 64)
    (ha : s.aligned base.toNat width count = true) :
    0 < width ∧ (s.addr base i).toNat % width = 0 := by
  obtain ⟨pos,div⟩ := s.aligned_iff.mp ha i hi
  refine ⟨pos,?_⟩
  rw [s.addr_nat h hi hw]
  have eq : ((base.toNat + s.offset i) % width : Nat) = (0 : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, offset,
      Int.toNat_of_nonneg (s.fits_iff.mp h i hi).1]
    exact div
  omega

/-- Virtual separation of simultaneous views in one bounded allocation.
This says nothing about physical aliasing between different translations. -/
theorem excludes (h : s.apart t count = true) (hi : i < count)
    (hs : s.fits cap count = true) (ht : t.fits cap count = true)
    (hw : base.toNat + cap ≤ 2 ^ 64) :
    ∀ j < t.size, s.size ≤
      (t.addr base i + BitVec.ofNat 64 j - s.addr base i).toNat := by
  intro j hj
  by_cases empty : s.size = 0
  · omega
  have bs := s.bound hs hi
  have bt := t.bound ht hi
  have sep := s.separate h hi
  have os : (s.offset i : Int) = s.start i := Int.toNat_of_nonneg (s.fits_iff.mp hs i hi).1
  have ot : (t.offset i : Int) = t.start i := Int.toNat_of_nonneg (t.fits_iff.mp ht i hi).1
  rw [BitVec.toNat_sub, BitVec.toNat_add,
    t.addr_nat ht hi (by omega), s.addr_nat hs hi (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + t.offset i + j < 2 ^ 64)]
  omega

end Slice
end CertiFFI.Card.Entry.CallSafety.Range
end
