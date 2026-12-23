/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StoreListWords

/-! Element-wise writes in any visiting order. The visited lanes hold the
result. Every other lane still holds its original bytes, and so does all
memory outside the destination. A source either avoids the destination or
starts at the same address. In both cases an unvisited lane reads as it did
before the loop. The result is a function of the index alone, so the memory
argument never mentions the operation applied to the elements. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.StoreLoop
open CertiFFI.Card.Walk (Bytes patch)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false

def lane (p : BitVec 64) (w i : Nat) := p + BitVec.ofNat 64 (w * i)

structure Mapped (V U : Bytes) (dst : BitVec 64) (w n : Nat) (seen : Nat → Prop)
    (out : Nat → BitVec (w * 8)) : Prop where
  low : dst.toNat + w * n ≤ 2 ^ 55
  written : ∀ j < n, seen j → wordView U (lane dst w j) w (out j)
  kept : ∀ j < n, ¬ seen j → SameOn V U (lane dst w j) w
  effect : Effect V U dst (w * n)

/-- Whole-array separation, or exactly the same start. -/
def ApartOrSame (dst src : BitVec 64) (size : Nat) : Prop :=
  Apart dst size src size ∨ src = dst

variable {V U : Bytes} {dst src : BitVec 64} {w n i j : Nat}
  {seen next : Nat → Prop} {out : Nat → BitVec (w * 8)} {d : BitVec (w * 8)}

private theorem fit (lt : i < n) : w * i + w ≤ w * n := by
  simpa only [Nat.mul_succ] using Nat.mul_le_mul_left w (show i + 1 ≤ n from lt)

theorem lane_toNat (low : dst.toNat + w * n ≤ 2 ^ 55) (hi : i < n) :
    (lane dst w i).toNat = dst.toNat + w * i := by
  have := fit (w := w) hi
  rw [lane, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : w * i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

/-- Element alignment needs no bound. A width divides the address space. -/
theorem lane_aligned (p : BitVec 64) (i : Nat) (width : w ∣ 2 ^ 64) (h : p.toNat % w = 0) :
    (lane p w i).toNat % w = 0 := by
  rw [lane, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ width, Nat.add_mod, h,
    Nat.mod_mod_of_dvd _ width, Nat.mul_mod_right]
  exact Nat.zero_mod _

private theorem lanes (low : dst.toNat + w * n ≤ 2 ^ 55) (hi : i < n) (hj : j < n) (ne : j ≠ i) :
    Apart (lane dst w i) w (lane dst w j) w := by
  intro l hl
  have fi := fit (w := w) hi
  have fj := fit (w := w) hj
  rw [BitVec.toNat_sub, lane_toNat low hi, BitVec.toNat_add, lane_toNat low hj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : l < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : dst.toNat + w * j + l < 2 ^ 64)]
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := fit (w := w) lt
    omega
  · have := fit (w := w) gt
    omega

private theorem inside (low : dst.toNat + w * n ≤ 2 ^ 55) (hi : i < n) {q : BitVec 64}
    (hq : w * n ≤ (q - dst).toNat) : w ≤ (q - lane dst w i).toNat := by
  have := fit (w := w) hi
  rw [lane, ← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : w * i < 2 ^ 64)]
  omega

theorem Mapped.start (low : dst.toNat + w * n ≤ 2 ^ 55) (none : ∀ j < n, ¬ seen j) :
    Mapped V V dst w n seen out :=
  ⟨low, fun j hj h => (none j hj h).elim, fun _ _ _ => SameOn.refl _ _ _, fun _ _ => rfl⟩

/-- Visit one new lane. The order of the visits is irrelevant. -/
theorem Mapped.step (h : Mapped V U dst w n seen out) (hi : i < n)
    (grow : ∀ j < n, next j ↔ seen j ∨ j = i) (eq : d = out i) :
    Mapped V (patch U (lane dst w i) w (fun j => d.extractLsb' (8 * j) 8)) dst w n next out := by
  have small : w ≤ 2 ^ 64 := by
    have := h.low
    have := fit (w := w) hi
    omega
  have frame := Effect.ofWord U (lane dst w i) w d
  refine ⟨h.low, ?_, ?_, ?_⟩
  · intro j hj visited
    by_cases e : j = i
    · subst j
      rw [← eq]
      exact wordView.ofPatch U _ w d small
    · exact View.carry (h.written j hj (((grow j hj).mp visited).resolve_right e))
        (frame.keep (lanes h.low hi hj e))
  · intro j hj fresh
    have e : j ≠ i := fun e => fresh ((grow j hj).mpr (.inr e))
    exact (h.kept j hj (fun s => fresh ((grow j hj).mpr (.inl s)))).trans
      (frame.keep (lanes h.low hi hj e))
  · intro q hq
    exact (frame q (inside h.low hi hq)).trans (h.effect q hq)

/-- The destination itself, before its lane is visited. -/
theorem Mapped.old (h : Mapped V U dst w n seen out) (hi : i < n) (fresh : ¬ seen i)
    (view : wordView V (lane dst w i) w d) : wordView U (lane dst w i) w d :=
  View.carry view (h.kept i hi fresh)

/-- A separate source is constant, before and after the write of a visit. -/
theorem Mapped.apart {r : Nat} {v : BitVec (r * 8)}
    (h : Mapped V U dst w n seen out) (sep : Apart dst (w * n) src (r * n))
    (hi : i < n) (view : wordView V (lane src r i) r v) : wordView U (lane src r i) r v :=
  View.carry view ((h.effect.keep sep).slice (r * i) r (fit hi))

theorem Mapped.source (h : Mapped V U dst w n seen out) (sep : ApartOrSame dst src (w * n))
    (hi : i < n) (fresh : ¬ seen i) (view : wordView V (lane src w i) w d) :
    wordView U (lane src w i) w d := by
  rcases sep with sep | same
  · exact h.apart sep hi view
  · subst src
    exact h.old hi fresh view

/-- Only the finished loop yields a list. Its frame covers all other bytes. -/
theorem Mapped.output {ys : List (BitVec (w * 8))} (h : Mapped V U dst w n seen out)
    (all : ∀ j < n, seen j) (len : ys.length = n) (eq : ∀ j < n, out j = ys[j]?.getD 0) :
    WordOutput V U dst w n ys := by
  refine ⟨len, ?_, h.effect⟩
  intro j hj
  rw [len] at hj
  rw [← eq j hj]
  exact h.written j hj (all j hj)

section Lists
variable {β γ δ ε : Type}

theorem at_replicate {a : β} (e : β) (hj : j < n) : a = (List.replicate n a)[j]?.getD e := by
  simp [hj]

theorem at_map (f : β → δ) (xs : List β) (b : β) (e : δ) (hj : j < xs.length) :
    f (xs[j]?.getD b) = (xs.map f)[j]?.getD e := by
  simp [hj]

theorem at_zip (f : β → γ → δ) (xs : List β) (ys : List γ) (b : β) (c : γ) (e : δ)
    (hj : j < xs.length) (hk : j < ys.length) :
    f (xs[j]?.getD b) (ys[j]?.getD c) = (List.zipWith f xs ys)[j]?.getD e := by
  simp [List.getElem?_zipWith, hj, hk]

theorem at_zip3 (f : β → γ → δ → ε) (xs : List β) (ys : List γ) (zs : List δ)
    (b : β) (c : γ) (d : δ) (e : ε)
    (hj : j < xs.length) (hk : j < ys.length) (hl : j < zs.length) :
    f (xs[j]?.getD b) (ys[j]?.getD c) (zs[j]?.getD d) =
      (List.zipWith (fun a p => f a p.1 p.2) xs (ys.zip zs))[j]?.getD e := by
  have pair : (ys.zip zs)[j]? = some (ys[j], zs[j]) := by
    rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega), List.getElem_zip]
  simp [List.getElem?_zipWith, pair, hj, hk, hl]
end Lists

end CertiFFI.Card.Entry.CallSafety.StoreLoop
end
