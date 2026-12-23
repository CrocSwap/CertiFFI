/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SavedReturn
public import CertiFFI.Card.Entry.CallSafety.StoreListWords

/-! A local array grows by whole-word stores. Its capacity fits in the live
allocation, but a load can only select a word in the initialized prefix.
All addresses are relative to entry SP, including after an SP adjustment. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.LocalArray
open CertiFFI.Card.Walk (Bytes)
open Saved (Word Spill)
open Versions StoreLoop
set_option autoImplicit false

def base (sp : Word) (back : Nat) := Saved.addr sp (- (back : Int))

def slot (sp : Word) (back i : Nat) := base sp back + BitVec.ofNat 64 (8 * i)

structure Live (V : Bytes) (sp : Word) (depth back cap : Nat) (xs : List Word) : Prop where
  below : depth ≤ sp.toNat
  low : sp.toNat ≤ 2^55
  allocated : back ≤ depth
  fits : 8 * cap ≤ back
  bound : xs.length ≤ cap
  words : Words V (base sp back) 8 xs

variable {V U : Bytes} {sp x : Word} {depth back cap i : Nat} {xs : List Word}

theorem start (V : Bytes) (below : depth ≤ sp.toNat) (low : sp.toNat ≤ 2^55)
    (allocated : back ≤ depth) (fits : 8 * cap ≤ back) :
    Live V sp depth back cap [] := by
  refine ⟨below, low, allocated, fits, Nat.zero_le _, ?_⟩
  intro j hj
  simp at hj

theorem Live.range (h : Live V sp depth back cap xs) :
    (base sp back).toNat + 8 * cap ≤ 2^55 := by
  have := h.below
  have := h.low
  have := h.allocated
  have := h.fits
  rw [base, Saved.addr, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_neg_eq_sub,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : back < 2^64)]
  omega

theorem Live.shiftDepth (h : Live V sp depth back cap xs) {next : Nat}
    (below : next ≤ sp.toNat) (retained : back ≤ next) :
    Live V sp next back cap xs :=
  ⟨below,h.low,retained,h.fits,h.bound,h.words⟩

theorem Live.carry (h : Live V sp depth back cap xs)
    (same : SameOn V U (base sp back) (8 * xs.length)) :
    Live U sp depth back cap xs := by
  refine ⟨h.below,h.low,h.allocated,h.fits,h.bound,?_⟩
  intro j hj
  exact (h.words j hj).carry (same.slice (8*j) 8 (by omega))

theorem Live.get (h : Live V sp depth back cap xs) (hi : i < xs.length) :
    Spill V (slot sp back i) 8 xs[i] :=
  h.words.get hi

theorem Live.atIndex (h : Live V sp depth back cap xs) (r : Word)
    (hi : r.toNat < xs.length) :
    Spill V (base sp back + (r <<< (3 : Nat))) 8 xs[r.toNat] := by
  have offset : r <<< (3 : Nat) = BitVec.ofNat 64 (8 * r.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]
  rw [offset]
  exact h.get hi

theorem Live.put (h : Live V sp depth back cap xs) (hi : i < xs.length)
    (write : Spill U (slot sp back i) 8 x)
    (frame : Effect V U (slot sp back i) 8) :
    Live U sp depth back cap (xs.set i x) := by
  refine ⟨h.below,h.low,h.allocated,h.fits,by simpa using h.bound,?_⟩
  have := h.range
  have := h.bound
  exact h.words.set (by omega) hi write frame

theorem Live.push (h : Live V sp depth back cap xs) (room : xs.length < cap)
    (write : Spill U (slot sp back xs.length) 8 x)
    (frame : Effect V U (slot sp back xs.length) 8) :
    Live U sp depth back cap (xs ++ [x]) := by
  have lim := h.range
  have retained : SameOn V U (base sp back) (8 * xs.length) := by
    apply frame.keep
    intro j hj
    unfold slot
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega : 8 * xs.length < 2^64),
      Nat.mod_eq_of_lt (by omega : (base sp back).toNat + j < 2^64),
      Nat.mod_eq_of_lt (by omega : (base sp back).toNat + 8 * xs.length < 2^64)]
    omega
  refine ⟨h.below,h.low,h.allocated,h.fits,by simp; omega,?_⟩
  intro j hj
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  by_cases old : j < xs.length
  · rw [List.getElem?_append_left old]
    exact (h.carry retained).words j old
  · obtain rfl : j = xs.length := by omega
    simp only [List.getElem?_append_right (Nat.le_refl xs.length), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    exact write

theorem Live.slotLow (h : Live V sp depth back cap xs) (hi : i < cap) :
    (slot sp back i).toNat + 8 ≤ 2^55 := by
  have := h.range
  rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * i < 2^64), Nat.mod_eq_of_lt (by omega)]
  omega

theorem Live.pushPatch (h : Live V sp depth back cap xs) (room : xs.length < cap)
    (x : Word) :
    Live (Walk.patch V (slot sp back xs.length) 8 (fun j => x.extractLsb' (8*j) 8))
      sp depth back cap (xs ++ [x]) :=
  h.push room (Spill.store V _ 8 x (by decide)) (Effect.ofWord V _ 8 x)

theorem Live.putPatch (h : Live V sp depth back cap xs) (hi : i < xs.length)
    (x : Word) :
    Live (Walk.patch V (slot sp back i) 8 (fun j => x.extractLsb' (8*j) 8))
      sp depth back cap (xs.set i x) :=
  h.put hi (Spill.store V _ 8 x (by decide)) (Effect.ofWord V _ 8 x)

end CertiFFI.Card.Entry.CallSafety.LocalArray
end
