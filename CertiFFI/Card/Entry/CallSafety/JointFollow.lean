/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWrite

/-! A struct behind a pointer in a field, only read, beside written areas.
Nothing has to be carried from block to block for it: `OthersUnchanged` says at every cut point that bytes in no written area are as at the call, and the
struct lies apart from all written areas. So `readNow` gives its contents after any stores and any calls. Its address is the library's `BlockGiven.pointer`:
the value that the field had AT THE CALL. A parent that is `update` may have been written since, by a store or by a callee that got it. The generator
refuses a store to this field, and following it after such a call. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Claim (memory bytes)
open Claim.Memory
set_option autoImplicit false

variable {E : Env} {s : State} {V : Bytes} {c : Block} {all : List Area} {meet : List (Nat × Nat × Meet)}

/-- A block at position `j` that is not written lies apart from every written area. `free`: `meet` names no pair with it. `low` is asked only for areas
with bytes: `Works` promises no bound for the stack of a function that uses none. -/
theorem clearUsed (sep : ApartAll meet all) {j : Nat} (hj : j < all.length) (still : all[j].written = false)
    (low : ∀ a ∈ all, a.size ≠ 0 → a.start.toNat + a.size ≤ 2^55) (free : ∀ i m, (i, j, m) ∉ meet ∧ (j, i, m) ∉ meet) :
    ∀ a ∈ all, a.written = true → ∀ k < all[j].size, ¬ bytes a.start a.size (all[j].start + BitVec.ofNat 64 k) := by
  intro a mem wr k hk ⟨n, hn, e⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have ne : i ≠ j := by
    rintro rfl
    exact absurd (still.symm.trans wr) (by decide)
  have far := sep.store hi hj ne wr (free i) (low _ mem (by omega)) (low _ (List.getElem_mem hj) (by omega)) (off := 0) (n := all[i].size) (by omega) k hk
  have zero : all[i].start + BitVec.ofNat 64 0 = all[i].start := BitVec.add_zero _
  rw [zero, e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
  exact absurd (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn) (Nat.not_lt.mpr far)

/-- `clearUsed` where the bound is known for all areas. -/
theorem clear (sep : ApartAll meet all) {j : Nat} (hj : j < all.length) (still : all[j].written = false)
    (low : ∀ a ∈ all, a.start.toNat + a.size ≤ 2^55) (free : ∀ i m, (i, j, m) ∉ meet ∧ (j, i, m) ∉ meet) :
    ∀ a ∈ all, a.written = true → ∀ k < all[j].size, ¬ bytes a.start a.size (all[j].start + BitVec.ofNat 64 k) :=
  clearUsed sep hj still (fun a mem _ => low a mem) free

/-- The contents of a struct that is only read, at any later point: as at the call. -/
theorem readNow {x : Contents c.parts} (given : BlockGiven c E s x) (use : c.use = .read) (inside : Inside c.size c.parts)
    (rest : OthersUnchanged s all V)
    (apart : ∀ a ∈ all, a.written = true → ∀ k < c.size, ¬ bytes a.start a.size (c.base s + BitVec.ofNat 64 k)) : BlockHolds s c V x := by
  have same : Versions.SameOn (memory s) V (c.base s) c.size := fun k hk => rest _ fun a m wr => apart a m wr k hk
  have now := BlockHolds.start given (Or.inl use)
  exact ⟨Holds.carry same c.parts x inside now.parts, fun tight k hk pad => (same k hk).trans (now.padding tight k hk pad)⟩
end CertiFFI.Card.Entry.CallSafety.Joint
end
