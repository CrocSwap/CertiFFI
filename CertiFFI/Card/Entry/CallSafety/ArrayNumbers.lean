/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksRules
/-! Numbers of several bytes that a function reads out of an array of bytes, from ANY place in it: the bytes of a file or of a packet. The place need not be a multiple of anything, and the number may lie across the end of a page.
`words8_view`, `ArrayGiven.load8` and `ArrayGiven.span8` in WorksRules.lean are the same for 8 bytes at every eighth place. For a step without a condition on the address: LoadAnyAddress.lean, `stepLdrPostNormal`, `stepLdrhPostNormal`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {E : Env} {s : State} {V : Bytes}

/-- The number that `k` bytes from place `i` on are, lowest byte first. -/
def numberFrom (xs : List (BitVec (1 * 8))) (i k : Nat) : BitVec (k * 8) := Versions.pack (fun j => xs.getD (i + j) 0) k

/-- If the memory holds the bytes, it holds this number. -/
theorem numberFrom_view {p : BitVec 64} {xs : List (BitVec (1 * 8))} (w : StoreLoop.Words V p 1 xs) {i k : Nat} (hi : i + k ≤ xs.length) :
    Versions.wordView V (p + BitVec.ofNat 64 i) k (numberFrom xs i k) := by
  refine Versions.View.packWord ?_
  intro j hj
  have byte : V (p + BitVec.ofNat 64 (1 * (i + j)) + BitVec.ofNat 64 0) = some ((xs[i + j]?.getD 0).extractLsb' (8 * 0) 8) := w (i + j) (by omega) 0 (by decide)
  have place : p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (1 * (i + j)) + BitVec.ofNat 64 0 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.one_mul, BitVec.add_zero]
  have value : (xs[i + j]?.getD 0).extractLsb' (8 * 0) 8 = xs.getD (i + j) 0 := by
    show BitVec.extractLsb' 0 (1 * 8) (xs[i + j]?.getD 0) = _
    rw [extract_all, List.getD_eq_getElem?_getD]
  show V (p + BitVec.ofNat 64 i + BitVec.ofNat 64 j) = some (xs.getD (i + j) 0)
  rw [place, byte]
  exact congrArg some value

/-- The permission for a load of `k` bytes from place `i` on, before any store. -/
theorem ArrayGiven.loadFrom {place : Place} {length : Length} {use : Use} {xs : List (BitVec (1 * 8))} (h : ArrayGiven ⟨1, place, length, use⟩ E s xs)
    (r : use = .read ∨ use = .update) {i k : Nat} (hi : i + k ≤ xs.length) :
    ReadOK s (memory s) (place.address s + BitVec.ofNat 64 i) k (numberFrom xs i k) := by
  have g := h.read r
  exact (g.1.sub i k (by show i + k ≤ 1 * xs.length; omega)).readOK (numberFrom_view g.2 hi)

/-- The same later, while the memory still holds the bytes. -/
theorem ArrayGiven.loadFrom_later {place : Place} {length : Length} {use : Use} {xs : List (BitVec (1 * 8))} (h : ArrayGiven ⟨1, place, length, use⟩ E s xs)
    (r : use = .read ∨ use = .update) (still : StoreLoop.Words V (place.address s) 1 xs) {i k : Nat} (hi : i + k ≤ xs.length) :
    ReadOK s V (place.address s + BitVec.ofNat 64 i) k (numberFrom xs i k) :=
  ((h.read r).1.sub i k (by show i + k ≤ 1 * xs.length; omega)).readOK (numberFrom_view still hi)

/-- That load lies in the areas of the claim. The listing states alignment 1. -/
theorem ArrayGiven.spanFrom {place : Place} {length : Length} {use : Use} {xs : List (BitVec (1 * 8))} (h : ArrayGiven ⟨1, place, length, use⟩ E s xs)
    {all : List Area} {w : Bool} (mem : (⟨w, place.address s, 1 * xs.length⟩ : Area) ∈ all) {i k : Nat} (hi : i + k ≤ xs.length) :
    CertiFFI.Card.Interrupt.SpanAt (InAreas all) (place.address s + BitVec.ofNat 64 i) k 1 := by
  have low : (place.address s).toNat + 1 * xs.length ≤ 2 ^ 55 := h.low
  refine ⟨?_, Nat.mod_one _, fun j hj => ⟨_, mem, i + j, ?_, ?_⟩⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · show i + j < 1 * xs.length
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
