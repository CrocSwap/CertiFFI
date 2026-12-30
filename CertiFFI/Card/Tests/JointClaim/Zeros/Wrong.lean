/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Zeros.Example
/-! Buffers: WRONG HEADERS that the header check refuses, one for each condition of `Buffered.fine`, and two that it lets through but that the call of Example.lean does not meet. -/
noncomputable section
namespace CertiFFI.Card.Tests.Zeros.Wrong
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std Example
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
/-- The header of zeros.c with other buffers, and if wanted with another use or with a text. -/
def with_ (bs : List Buffered) (use : Use := .read) (texts : List Nat := []) (parts : List Part := [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩]) : Bool :=
  ({ code := fun _ => CertiFFI.Card.Tests.Zeros.code, structs := [{ first := ⟨.reg 0, 16, 8, parts, use, false, false⟩, count := .is (.reg 1), texts, buffers := bs }], free18 := true, kept := 18, answer := .bits 0 0 64 } : Header).sound 0
/-- The right one, so that the others are not refused for another reason. -/
theorem right : with_ [⟨0, (8, 4), some (12, 4, [(0, 0)])⟩] = true ∧ with_ [⟨0, (8, 4), none⟩] = true ∧ with_ [] .update = true ∧ with_ [] .read [0] = true := by decide +kernel
/-- The function may write the structs: then it could turn the pointer round. -/
theorem written : with_ [⟨0, (8, 4), none⟩] .update = false := by decide +kernel
/-- The pointer is no declared field, or not one of 8 bytes. -/
theorem no_pointer : with_ [⟨4, (8, 4), none⟩] = false ∧ with_ [⟨12, (8, 4), none⟩] = false := by decide +kernel
/-- The number is no declared field, or has another size than the field. -/
theorem no_count : with_ [⟨0, (10, 4), none⟩] = false ∧ with_ [⟨0, (8, 8), none⟩] = false ∧ with_ [⟨0, (8, 2), none⟩] = false := by decide +kernel
/-- The pointer is its own number. -/
theorem self : with_ [⟨0, (0, 8), none⟩] = false := by decide +kernel
/-- `only`: an unknown field, no value at all, a value that the field can't have, the pointer itself. -/
theorem only_ : with_ [⟨0, (8, 4), some (14, 4, [(0, 0)])⟩] = false ∧ with_ [⟨0, (8, 4), some (12, 4, [])⟩] = false ∧ with_ [⟨0, (8, 4), some (12, 4, [(0, 2^32)])⟩] = false ∧ with_ [⟨0, (8, 4), some (0, 8, [(0, 0)])⟩] = false := by decide +kernel
/-- One pointer named twice, or as a text and as a buffer. -/
theorem twice : with_ [⟨0, (8, 4), none⟩, ⟨0, (12, 4), none⟩] = false ∧ with_ [⟨0, (8, 4), none⟩] .read [0] = false := by decide +kernel
/-- A field with a range of its own. -/
theorem ranged : with_ [⟨0, (8, 4), none⟩] .read [] [⟨0, 8, 1, []⟩, ⟨8, 4, 1, [(0, 9)]⟩, ⟨12, 4, 1, []⟩] = false := by decide +kernel

/-! ## Headers that are sound, but say something else -/
abbrev other (only : Option (Nat × Nat × Ranges)) : StructArray := { pieces with buffers := [⟨0, (8, 4), only⟩] }
/-- Whoever asks for the buffer of the piece of kind 1 asks for bytes at 2^61, where no program can read: the call of the example does not meet such a header. -/
theorem asks_too_much (only : Option (Nat × Nat × Ranges)) (has : (other only).Has s0 4 ⟨0, (8, 4), only⟩) (rs : List (StructRow (other only))) : ¬ StructsGiven (other only) machine s0 rs := by
  intro g
  have n : (arg 64 s0 1).toNat = rs.length := Option.some.inj g.count
  rw [a1] at n
  have h : 4 < rs.length := by rw [← n]; decide
  obtain ⟨len, each⟩ := g.buffers 4 h
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp len
  have b := each 0 (show 0 < 1 by decide) (by rw [hx]; exact Nat.one_pos)
  simp only [hx, List.getElem_cons_zero] at b
  obtain ⟨np, nl, _⟩ := numbers (by decide) e4
  cases x with
  | none => exact b has
  | some xs =>
    rcases b.2 with ⟨_, z⟩ | a
    · have z : (number (memory s0) ((pieces.at 4).base s0 + BitVec.ofNat 64 8) 4).toNat = 0 := z
      rw [nl] at z; revert z; decide
    · have c := a.count
      change (if (pieces.at 4).base s0 = 0 then 0 else (number (memory s0) ((pieces.at 4).base s0 + BitVec.ofNat 64 8) 4).toNat) = xs.length at c
      rw [ite_eq_right (some_ 4 (by decide)), nl] at c
      have low := a.low
      change ((if (pieces.at 4).base s0 = 0 then 0 else number (memory s0) ((pieces.at 4).base s0 + BitVec.ofNat 64 0) 8).toNat + 1 * xs.length) ≤ 2^55 at low
      rw [ite_eq_right (some_ 4 (by decide)), np] at low
      have low : 0x2000000000000000 + 1 * xs.length ≤ 2^55 := low
      omega
/-- Without `only`: every piece must have a readable buffer. -/
theorem without_only (rs : List (StructRow (other none))) : ¬ StructsGiven (other none) machine s0 rs := asks_too_much none trivial rs
/-- `only` turned round: the buffers of all pieces whose `kind` is NOT 0. -/
theorem turned_round (rs : List (StructRow (other (some (12, 4, [(1, 2^32 - 1)]))))) : ¬ StructsGiven (other (some (12, 4, [(1, 2^32 - 1)]))) machine s0 rs := by
  refine asks_too_much _ ?_ rs
  show Ranges.has [(1, 2^32 - 1)] (number (memory s0) ((pieces.at 4).base s0 + BitVec.ofNat 64 12) 4).toNat
  rw [(numbers (by decide) e4).2.2]; exact .inr ⟨(1, 2^32 - 1), List.mem_singleton.mpr rfl, by decide, by decide⟩
#print axioms right
#print axioms asks_too_much
#print axioms turned_round
end CertiFFI.Card.Tests.Zeros.Wrong
end
