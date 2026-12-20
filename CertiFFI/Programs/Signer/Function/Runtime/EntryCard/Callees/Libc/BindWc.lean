/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.WcslenEmpty
public import CertiFFI.Programs.Signer.Function.Runtime.Listings.WcslenPaths

/-! The scratch wcslen walk's table is the generated listing: same words, and for each of the four
exits the same row-to-word index and pc column, with the generated trip count equal to `m`. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.Bind.Wcslen
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen
set_option autoImplicit false
set_option maxRecDepth 20000

theorem words_eq : ∀ i, CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.words i = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.words i
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl
  | _ + 30 => rfl

theorem pre (e : Wc) {k : Nat} (h : k < 10) : e.sidx k = k := by
  unfold Wc.sidx
  rw [ite_eq_left h]

theorem inLoop (e : Wc) {k : Nat} (lo : 10 ≤ k) (hi : k < e.T) :
    e.sidx k = Wc.cyc ((k - 10) % 9) := by
  unfold Wc.sidx
  rw [ite_eq_right (by omega), ite_eq_left hi]

theorem inTail (e : Wc) {k : Nat} (h : e.T ≤ k) : e.sidx k = e.tail (k - e.T) := by
  unfold Wc.sidx
  rw [ite_eq_right (by have := e.T; unfold Wc.T at h; omega), ite_eq_right (by omega)]

/-- The generated body starts two rows later than the walk's cycle. -/
theorem shift : ∀ r : Fin 9, Wc.cyc ((r.val + 2) % 9) = 10 + r.val := by decide

namespace X1

theorem T_eq (e : Wc) (hx : e.x = 1) : e.T = 12 + 9 * e.m := by
  have hR : e.R = 2 := by simp [Wc.R, hx]
  unfold Wc.T
  omega

theorem len_eq (e : Wc) (hx : e.x = 1) : e.len = 9 * e.m + 15 := by
  have hT := T_eq e hx
  have ht : e.tl = 2 := by simp [Wc.tl, hx]
  unfold Wc.len
  omega

theorem sidx_eq (e : Wc) (hx : e.x = 1) {k : Nat} (hk : k < e.len) :
    e.sidx k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.sidx e.m k := by
  have hT := T_eq e hx
  rw [len_eq e hx] at hk
  by_cases h10 : k < 10
  · rw [pre e h10]
    unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.sidx
    rw [ite_eq_left (by omega)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  by_cases h12 : k < 12
  · rcases (by omega : k = 10 ∨ k = 11) with rfl | rfl <;>
      rw [inLoop e (by omega) (by omega)] <;> rfl
  by_cases hb : k < 12 + 9 * e.m
  · rw [inLoop e (by omega) (by omega)]
    unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.sidx
    rw [ite_eq_right h12, ite_eq_left hb, show (k - 10) % 9 = ((k - 12) % 9 + 2) % 9 by omega]
    exact shift ⟨(k - 12) % 9, Nat.mod_lt _ (by decide)⟩
  · obtain ⟨p, rfl, hp⟩ : ∃ p, k = 12 + 9 * e.m + p ∧ p < 3 :=
      ⟨k - (12 + 9 * e.m), by omega, by omega⟩
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with
      rfl | rfl | rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 0 - e.T = 0 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 0 - (12 + 9 * e.m) = 0 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 1 - e.T = 1 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 1 - (12 + 9 * e.m) = 1 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 2 - e.T = 2 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 2 - (12 + 9 * e.m) = 2 by omega]
      rfl

theorem pc_eq (e : Wc) (hx : e.x = 1) (k : Nat) :
    e.pcAt k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.pcAt e.entry e.g0[30] e.m k := by
  have hl := len_eq e hx
  unfold Wc.pcAt CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.pcAt
  by_cases h : k < e.len
  · rw [ite_eq_left h, ite_eq_left (by omega), sidx_eq e hx h]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- With `x = 1` the walk's table reads the generated `Exit18` path with `m` full trips. -/
theorem table_eq (e : Wc) (hx : e.x = 1) :
    (table e).len = 9 * e.m + 15 ∧
    (∀ k < (table e).len, (table e).word k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.words (CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.sidx e.m k)) ∧
    ∀ k, (table e).pc k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit18.pcAt e.entry e.g0[30] e.m k :=
  ⟨len_eq e hx, fun k hk => by
    show CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.words (e.sidx k) = _
    rw [words_eq, sidx_eq e hx hk], pc_eq e hx⟩

end X1

namespace X2

theorem T_eq (e : Wc) (hx : e.x = 2) : e.T = 14 + 9 * e.m := by
  have hR : e.R = 4 := by simp [Wc.R, hx]
  unfold Wc.T
  omega

theorem len_eq (e : Wc) (hx : e.x = 2) : e.len = 9 * e.m + 17 := by
  have hT := T_eq e hx
  have ht : e.tl = 2 := by simp [Wc.tl, hx]
  unfold Wc.len
  omega

theorem sidx_eq (e : Wc) (hx : e.x = 2) {k : Nat} (hk : k < e.len) :
    e.sidx k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.sidx e.m k := by
  have hT := T_eq e hx
  rw [len_eq e hx] at hk
  by_cases h10 : k < 10
  · rw [pre e h10]
    unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.sidx
    rw [ite_eq_left (by omega)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  by_cases h12 : k < 12
  · rcases (by omega : k = 10 ∨ k = 11) with rfl | rfl <;>
      rw [inLoop e (by omega) (by omega)] <;> rfl
  by_cases hb : k < 12 + 9 * e.m
  · rw [inLoop e (by omega) (by omega)]
    unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.sidx
    rw [ite_eq_right h12, ite_eq_left hb, show (k - 10) % 9 = ((k - 12) % 9 + 2) % 9 by omega]
    exact shift ⟨(k - 12) % 9, Nat.mod_lt _ (by decide)⟩
  · obtain ⟨p, rfl, hp⟩ : ∃ p, k = 12 + 9 * e.m + p ∧ p < 5 :=
      ⟨k - (12 + 9 * e.m), by omega, by omega⟩
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with
      rfl | rfl | rfl | rfl | rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 0 - 10) % 9 = 2 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 0 - (12 + 9 * e.m) = 0 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 1 - 10) % 9 = 3 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 1 - (12 + 9 * e.m) = 1 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 2 - e.T = 0 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 2 - (12 + 9 * e.m) = 2 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 3 - e.T = 1 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 3 - (12 + 9 * e.m) = 3 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 4 - e.T = 2 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 4 - (12 + 9 * e.m) = 4 by omega]
      rfl

theorem pc_eq (e : Wc) (hx : e.x = 2) (k : Nat) :
    e.pcAt k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.pcAt e.entry e.g0[30] e.m k := by
  have hl := len_eq e hx
  unfold Wc.pcAt CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.pcAt
  by_cases h : k < e.len
  · rw [ite_eq_left h, ite_eq_left (by omega), sidx_eq e hx h]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- With `x = 2` the walk's table reads the generated `Exit11` path with `m` full trips. -/
theorem table_eq (e : Wc) (hx : e.x = 2) :
    (table e).len = 9 * e.m + 17 ∧
    (∀ k < (table e).len, (table e).word k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.words (CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.sidx e.m k)) ∧
    ∀ k, (table e).pc k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit11.pcAt e.entry e.g0[30] e.m k :=
  ⟨len_eq e hx, fun k hk => by
    show CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.words (e.sidx k) = _
    rw [words_eq, sidx_eq e hx hk], pc_eq e hx⟩

end X2

namespace X3

theorem T_eq (e : Wc) (hx : e.x = 3) : e.T = 16 + 9 * e.m := by
  have hR : e.R = 6 := by simp [Wc.R, hx]
  unfold Wc.T
  omega

theorem len_eq (e : Wc) (hx : e.x = 3) : e.len = 9 * e.m + 19 := by
  have hT := T_eq e hx
  have ht : e.tl = 2 := by simp [Wc.tl, hx]
  unfold Wc.len
  omega

theorem sidx_eq (e : Wc) (hx : e.x = 3) {k : Nat} (hk : k < e.len) :
    e.sidx k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx e.m k := by
  have hT := T_eq e hx
  rw [len_eq e hx] at hk
  by_cases h10 : k < 10
  · rw [pre e h10]
    unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx
    rw [ite_eq_left (by omega)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  by_cases h12 : k < 12
  · rcases (by omega : k = 10 ∨ k = 11) with rfl | rfl <;>
      rw [inLoop e (by omega) (by omega)] <;> rfl
  by_cases hb : k < 12 + 9 * e.m
  · rw [inLoop e (by omega) (by omega)]
    unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx
    rw [ite_eq_right h12, ite_eq_left hb, show (k - 10) % 9 = ((k - 12) % 9 + 2) % 9 by omega]
    exact shift ⟨(k - 12) % 9, Nat.mod_lt _ (by decide)⟩
  · obtain ⟨p, rfl, hp⟩ : ∃ p, k = 12 + 9 * e.m + p ∧ p < 7 :=
      ⟨k - (12 + 9 * e.m), by omega, by omega⟩
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 0 - 10) % 9 = 2 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 0 - (12 + 9 * e.m) = 0 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 1 - 10) % 9 = 3 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 1 - (12 + 9 * e.m) = 1 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 2 - 10) % 9 = 4 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 2 - (12 + 9 * e.m) = 2 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 3 - 10) % 9 = 5 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 3 - (12 + 9 * e.m) = 3 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 4 - e.T = 0 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 4 - (12 + 9 * e.m) = 4 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 5 - e.T = 1 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 5 - (12 + 9 * e.m) = 5 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 6 - e.T = 2 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 6 - (12 + 9 * e.m) = 6 by omega]
      rfl

theorem pc_eq (e : Wc) (hx : e.x = 3) (k : Nat) :
    e.pcAt k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.pcAt e.entry e.g0[30] e.m k := by
  have hl := len_eq e hx
  unfold Wc.pcAt CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.pcAt
  by_cases h : k < e.len
  · rw [ite_eq_left h, ite_eq_left (by omega), sidx_eq e hx h]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- With `x = 3` the walk's table reads the generated `Exit13` path with `m` full trips. -/
theorem table_eq (e : Wc) (hx : e.x = 3) :
    (table e).len = 9 * e.m + 19 ∧
    (∀ k < (table e).len, (table e).word k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.words (CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.sidx e.m k)) ∧
    ∀ k, (table e).pc k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit13.pcAt e.entry e.g0[30] e.m k :=
  ⟨len_eq e hx, fun k hk => by
    show CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.words (e.sidx k) = _
    rw [words_eq, sidx_eq e hx hk], pc_eq e hx⟩

end X3

namespace X4

theorem T_eq (e : Wc) (hx : e.x = 4) : e.T = 19 + 9 * e.m := by
  have hR : e.R = 9 := by simp [Wc.R, hx]
  unfold Wc.T
  omega

theorem len_eq (e : Wc) (hx : e.x = 4) : e.len = 9 * e.m + 21 := by
  have hT := T_eq e hx
  have ht : e.tl = 1 := by simp [Wc.tl, hx]
  unfold Wc.len
  omega

theorem sidx_eq (e : Wc) (hx : e.x = 4) {k : Nat} (hk : k < e.len) :
    e.sidx k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx e.m k := by
  have hT := T_eq e hx
  rw [len_eq e hx] at hk
  by_cases h10 : k < 10
  · rw [pre e h10]
    unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
    rw [ite_eq_left (by omega)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  by_cases h12 : k < 12
  · rcases (by omega : k = 10 ∨ k = 11) with rfl | rfl <;>
      rw [inLoop e (by omega) (by omega)] <;> rfl
  by_cases hb : k < 12 + 9 * e.m
  · rw [inLoop e (by omega) (by omega)]
    unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
    rw [ite_eq_right h12, ite_eq_left hb, show (k - 10) % 9 = ((k - 12) % 9 + 2) % 9 by omega]
    exact shift ⟨(k - 12) % 9, Nat.mod_lt _ (by decide)⟩
  · obtain ⟨p, rfl, hp⟩ : ∃ p, k = 12 + 9 * e.m + p ∧ p < 9 :=
      ⟨k - (12 + 9 * e.m), by omega, by omega⟩
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 0 - 10) % 9 = 2 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 0 - (12 + 9 * e.m) = 0 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 1 - 10) % 9 = 3 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 1 - (12 + 9 * e.m) = 1 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 2 - 10) % 9 = 4 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 2 - (12 + 9 * e.m) = 2 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 3 - 10) % 9 = 5 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 3 - (12 + 9 * e.m) = 3 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 4 - 10) % 9 = 6 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 4 - (12 + 9 * e.m) = 4 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 5 - 10) % 9 = 7 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 5 - (12 + 9 * e.m) = 5 by omega]
      rfl
    · rw [inLoop e (by omega) (by omega), show (12 + 9 * e.m + 6 - 10) % 9 = 8 by omega]
      unfold CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 6 - (12 + 9 * e.m) = 6 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 7 - e.T = 0 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 7 - (12 + 9 * e.m) = 7 by omega]
      rfl
    · rw [inTail e (by omega), show 12 + 9 * e.m + 8 - e.T = 1 by omega]
      unfold Wc.tail CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx
      rw [hx, ite_eq_right (by omega), ite_eq_right (by omega),
        show 12 + 9 * e.m + 8 - (12 + 9 * e.m) = 8 by omega]
      rfl

theorem pc_eq (e : Wc) (hx : e.x = 4) (k : Nat) :
    e.pcAt k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.pcAt e.entry e.g0[30] e.m k := by
  have hl := len_eq e hx
  unfold Wc.pcAt CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.pcAt
  by_cases h : k < e.len
  · rw [ite_eq_left h, ite_eq_left (by omega), sidx_eq e hx h]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- With `x = 4` the walk's table reads the generated `Exit16` path with `m` full trips. -/
theorem table_eq (e : Wc) (hx : e.x = 4) :
    (table e).len = 9 * e.m + 21 ∧
    (∀ k < (table e).len, (table e).word k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.words (CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.sidx e.m k)) ∧
    ∀ k, (table e).pc k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.Exit16.pcAt e.entry e.g0[30] e.m k :=
  ⟨len_eq e hx, fun k hk => by
    show CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Wcslen.words (e.sidx k) = _
    rw [words_eq, sidx_eq e hx hk], pc_eq e hx⟩

end X4

/-- The empty-string walk's nine rows are the generated `empty` path, in order. -/
theorem empty_eq (e : Wc) :
    (Empty.table e).len = 9 ∧
    (∀ k, (Empty.table e).word k = CertiFFI.Programs.Signer.Runtime.Listings.Wcslen.words (Empty.sidx k)) ∧
    (List.range 9).map Empty.sidx = [0, 1, 2, 3, 4, 28, 29, 20, 21] :=
  ⟨rfl, fun _ => words_eq _, rfl⟩

end CertiFFI.Programs.Signer.Runtime.Bind.Wcslen
end
