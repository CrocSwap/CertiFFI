/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim

/-! Trials for `Place.plus`: an array that begins at a pointer plus a number from memory. Each refused header differs from the right one, `right`, in one thing only. The example with a proof: `view_at`. -/
namespace CertiFFI.Card.Tests.JointClaim.MovedArrays
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint CertiFFI.Card.Walk
set_option autoImplicit false

/-- `ret`. The headers are what is tried here, not a function. -/
def text : Listing.Text := ⟨0, 1, fun _ => 0xD65F03C0, fun _ => .ret ⟨30⟩, fun i => (Listing.Op.ret ⟨30⟩).indices i⟩
def code : Code := ⟨0, text, fun _ => 1⟩
/-- base, 8 bytes at 0; begin, 4 bytes at 8; size, 4 bytes at 12. -/
def view : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩], .read, false, false⟩
/-- `base + begin`. -/
def start : Place := .plus (.stored (.reg 0) 0) (.reg 0) 8 4
def row : ArrayArg := ⟨1, start, .stored (.reg 0) 12 4, .read⟩
def right : Header := { code := fun _ => code, blocks := [view], arrays := [row], kept := 18, answer := .void }
noncomputable def places (b : List Block) (a : List ArrayArg) : Bool := ({ right with blocks := b, arrays := a } : Header).sound 0

theorem right_sound : right.sound 0 = true := by decide +kernel
/-- Also written, with a length that the caller chooses, and with the number behind another pointer than the start. -/
theorem right_others : places [view] [{ row with use := .update }] = true ∧ places [view] [{ row with length := .given }] = true ∧
    places [{ view with place := .reg 1 }] [{ row with place := .plus (.reg 0) (.reg 1) 8 4, length := .given }] = true := by decide +kernel

/-! ## The number -/
/-- No declared part: in the middle of one, a wrong size, or behind the struct. -/
theorem no_part : [(9, 4), (8, 2), (8, 8), (16, 4)].any (fun n => places [view] [{ row with place := .plus (.stored (.reg 0) 0) (.reg 0) n.1 n.2 }]) = false := by decide +kernel
/-- The pointer itself taken as the number. -/
theorem pointer_as_number : places [view] [{ row with place := .plus (.stored (.reg 0) 0) (.reg 0) 0 8 }] = false := by decide +kernel
/-- Behind a pointer to which no struct belongs. -/
theorem nobodys_number : places [view] [{ row with place := .plus (.stored (.reg 0) 0) (.reg 1) 8 4 }] = false := by decide +kernel
/-- A struct that may be NULL: the array would silently begin at the pointer without the number. -/
theorem maybe_no_number : places [{ view with null := true }] [row] = false ∧
    places [{ view with place := .reg 1, null := true }] [{ row with place := .plus (.reg 0) (.reg 1) 8 4, length := .given }] = false := by decide +kernel

/-! ## The array -/
/-- Elements of more than one byte: the claim would be silent for each number that is no multiple. -/
theorem wide : [2, 4, 8].any (fun z => places [view] [{ row with size := z }]) = false := by decide +kernel
/-- Only outermost. -/
theorem inside : [.after start 4, .before start 4, .stored start 8, .plus start (.reg 0) 8 4, .plus (.reg 0) start 8 4].any (fun p => places [view] [{ row with place := p, length := .given }]) = false := by decide +kernel
/-- Not counted from the stack pointer, on neither side. -/
theorem stack : [.plus (.belowSP 0) (.reg 0) 8 4, .plus (.stored (.reg 0) 0) (.belowSP 16) 8 4].any (fun p => places [view] [{ row with place := p, length := .given }]) = false := by decide +kernel

/-! ## Nowhere else -/
theorem in_block : places [view, ⟨start, 8, 1, [⟨0, 1, 8, []⟩], .read, false, false⟩] [] = false := by decide +kernel
def records (count : Count) : StructArray := { first := ⟨.reg 1, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, count }
theorem in_structs : ({ right with arrays := [], structs := [records (.endsAt (.stored (.reg 0) 0))] } : Header).sound 0 = true ∧
    ({ right with arrays := [], structs := [records (.endsAt start)] } : Header).sound 0 = false := by decide +kernel
/-- `nullable` speaks of a pointer that the caller passes. -/
theorem in_nullable : nullableSound [{ row with length := .upTo [(0, 0)] none }] [0] = false ∧ nullableSound [{ row with place := .reg 0, length := .upTo [(0, 0)] none }] [0] = true := by decide +kernel
/-- The older claims and the descriptions of assumed functions take the check without `chosen`. -/
theorem in_older_claims : Works.headerSound [view] [row] [] [] 18 .void [] 0 = false ∧ Works.headerSound [view] [row] [] [] 18 .void [] 0 true = true := by decide +kernel

/-! ## Together with `points` -/
/-- The pointer in the struct may be one that leads to a fixed place in the file (`points`); the place of the array itself is no pointer that stands anywhere, so it can't be named there. -/
theorem with_points : ({ right with points := [(.stored (.reg 0) 0, 0x2000)] } : Header).sound 0 = true ∧ ({ right with points := [(start, 0x2000)] } : Header).sound 0 = false := by decide +kernel

/-! ## Two arrays -/
/-- One at the pointer and one behind it: two roots, so the header doesn't count them as lying apart, whatever stands in it. That they lie apart is a condition on the call (`ApartAll`). -/
theorem two_roots : start.split.1 ≠ (Place.stored (.reg 0) 0).split.1 := by decide +kernel
/-! ## A sum that is too large -/
/-- A pointer near 2^64, as after a subtraction, plus a number that brings the sum back to a small address: with wrapping it would be 0x1000. Here it stays at the last address, and no array lies there. -/
theorem wraps : Place.moved 0xfffffffffffff000#64 0x2000 = 0xffffffffffffffff#64 ∧ 0xfffffffffffff000#64 + BitVec.ofNat 64 0x2000 = 0x1000#64 := by decide +kernel
/-- For every array at a `plus`, also an empty one: the plain sum is at most 2^55. -/
theorem covered_only_if {p q : Place} {o z : Nat} {size : Nat} {length : Length} {use : Use} {E : CertiFFI.Card.Walk.Region.Env} {s : IsaWitness.Std.State} {xs : List (BitVec (size * 8))}
    {a : BitVec 64} {d : BitVec (z * 8)} (pointer : p.address s = a) (there : a ≠ 0) (behind : q.address s ≠ 0)
    (field : CertiFFI.Card.Entry.CallSafety.Versions.wordView (memory s) (q.address s + BitVec.ofNat 64 o) z d) (given : ArrayGiven ⟨size, .plus p q o z, length, use⟩ E s xs) :
    a.toNat + d.toNat + size * xs.length ≤ 2^55 := Place.moved_low (Place.plus_address pointer there behind field ▸ given.low)
end CertiFFI.Card.Tests.JointClaim.MovedArrays

#print axioms CertiFFI.Card.Tests.JointClaim.MovedArrays.right_sound
#print axioms CertiFFI.Card.Tests.JointClaim.MovedArrays.covered_only_if
