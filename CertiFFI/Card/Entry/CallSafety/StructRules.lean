/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksStructs
public import CertiFFI.Card.Entry.CallSafety.MemoryValues

/-! Rules for proofs about arrays of structs (WorksStructs.lean): where struct `i` starts, that two structs share no byte, the field of the end entry, and the text behind a field.
The last two are about areas in general: every area of a claim lies apart from the stack, which is the first one and written. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {t : StructArray} {E : Env} {s : State}

/-- Where struct `i` starts, for an array that is not at NULL. -/
theorem StructArray.at_base (t : StructArray) (s : State) (i : Nat) (there : t.first.base s ≠ 0) :
    (t.at i).base s = t.first.base s + BitVec.ofNat 64 (t.first.size * i) := by
  show (if t.first.place.address s = 0 then 0 else _) = _
  exact ite_eq_right there
theorem StructArray.at_zero (t : StructArray) (s : State) : (t.at 0).base s = t.first.base s := by
  show (if t.first.place.address s = 0 then 0 else t.first.place.address s + BitVec.ofNat 64 (t.first.size * 0)) = t.first.place.address s
  split
  · next h => exact h.symm
  · simp
/-- `k` structs further: what `add x, x, #size` and `ldr y, [x, #size]!` do. -/
theorem StructArray.at_step (t : StructArray) (s : State) (i k : Nat) (there : t.first.base s ≠ 0) :
    (t.at i).base s + BitVec.ofNat 64 (t.first.size * k) = (t.at (i + k)).base s := by
  rw [t.at_base s i there, t.at_base s (i + k) there, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
theorem StructsGiven.at_toNat {xs : List (StructRow t)} (h : StructsGiven t E s xs) (there : t.first.base s ≠ 0) {i : Nat} (hi : i ≤ xs.length) :
    ((t.at i).base s).toNat = (t.first.base s).toNat + t.first.size * i := by
  have low := h.low
  have m : t.first.size * i ≤ t.first.size * (xs.length + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [t.at_base s i there, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t.first.size * i < 2^64), Nat.mod_eq_of_lt (by omega)]
/-- Two structs of one array share no byte. -/
theorem StructsGiven.apart {xs : List (StructRow t)} (h : StructsGiven t E s xs) (there : t.first.base s ≠ 0) {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) (lt : i < j) : ((t.at i).base s).toNat + t.first.size ≤ ((t.at j).base s).toNat := by
  rw [h.at_toNat there (Nat.le_of_lt hi), h.at_toNat there (Nat.le_of_lt hj)]
  have := Nat.mul_le_mul_left t.first.size (show i + 1 ≤ j from lt)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega
/-- With `until`: the field of the end entry can be read, and holds a value of `stop`. -/
theorem Counted.last {o z : Nat} {stop : Ranges} {n : Nat} (until_ : t.count = .until o z stop) (h : t.Counted s n) :
    stop.has (number (memory s) ((t.at n).base s + BitVec.ofNat 64 o) z).toNat ∧
      ReadOK s (memory s) ((t.at n).base s + BitVec.ofNat 64 o) z (number (memory s) ((t.at n).base s + BitVec.ofNat 64 o) z) := by
  unfold StructArray.Counted at h
  rw [until_] at h
  obtain ⟨_, has, grant⟩ := h
  refine ⟨has, grant.readOK (Versions.View.packWord fun i hi => ?_)⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (grant.present i hi)
  show memory s _ = some ((memory s _).getD 0)
  rw [show memory s ((t.at n).base s + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some b from hb]; rfl

/-- A text of the claim, that ends with its 0 byte and is only read: `ys` and the 0 byte, no other byte is 0, and each can be read. -/
theorem ArrayGiven.text {p : Place} {xs : List (BitVec (1 * 8))} (g : ArrayGiven ⟨1, p, .upTo [(0, 0)] none, .read⟩ E s xs) :
    ∃ ys : List (BitVec 8), xs = ys ++ [0#8] ∧ (∀ b ∈ ys, b ≠ 0#8) ∧ (p.address s).toNat + (ys ++ [0#8]).length ≤ 2^55 ∧
      ∀ i (h : i < (ys ++ [0#8]).length), ReadOK s (memory s) (p.address s + BitVec.ofNat 64 i) 1 (ys ++ [0#8])[i] := by
  obtain ⟨before, last, eq, inner, ends⟩ := g.count
  cases last with
  | none => exact absurd ends (by simp)
  | some z =>
    have zero : z = 0#8 := by
      rcases ends with h | ⟨r, h, _, le⟩
      · exact absurd h (by simp)
      · obtain rfl : r = (0, 0) := by simpa using h
        exact BitVec.eq_of_toNat_eq (Nat.le_zero.mp le)
    have whole : xs = before ++ [0#8] := by rw [eq, zero]; rfl
    subst whole
    obtain ⟨grant, words⟩ := g.read (Or.inl rfl)
    have low := g.low
    refine ⟨before, rfl, fun b mem z => inner b mem (Or.inr ⟨(0, 0), by simp, by simp, by rw [z]; exact Nat.le_refl 0⟩), by simpa using low, fun i h => ?_⟩
    exact (grant.sub i 1 (by simp at h ⊢; omega)).readOK (V := memory s) (d := (before ++ [0#8])[i]) (by have w := StoreLoop.Words.get words h; rwa [Nat.one_mul] at w)

theorem ApartAll.outside_first {a : BitVec 64} {n : Nat} {all : List Area} (h : ApartAll [] (⟨true, a, n⟩ :: all)) (small : n ≤ 2^55) {b : Area} (mem : b ∈ all) :
    ∀ q, bytes b.start b.size q → ¬ bytes a n q := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  have far : Versions.Apart a n all[i].start all[i].size := by
    rcases h 0 (i + 1) (by simp) (by simpa using hi) (by omega) with x | x | x | x
    · exact absurd x.1 (by simp)
    · simpa using x
    · exact absurd x.1 (by simp)
    · exact absurd x (by simp)
  rintro q ⟨k, hk, rfl⟩ ⟨j, hj, e⟩
  have f := far k hk
  rw [e, BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at f
  omega
#print axioms Counted.last
#print axioms ArrayGiven.text
#print axioms ApartAll.outside_first
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
