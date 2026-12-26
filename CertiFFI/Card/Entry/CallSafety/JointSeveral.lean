/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointFrame

/-! What a function with several structs needs besides the steps for one: the areas lie apart in pairs, and a store into
one struct leaves the others as they were. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Claim.Memory
set_option autoImplicit false

variable {s : State} {V U : Bytes}

/-- Two areas of the claim, of which the first is written. -/
theorem apart_at {all : List Area} (sep : ApartAll [] all) (i j : Nat) (hi : i < all.length) (hj : j < all.length) (ne : i ≠ j)
    (written : all[i].written = true) (lowI : all[i].start.toNat + all[i].size ≤ 2^55) (lowJ : all[j].start.toNat + all[j].size ≤ 2^55) :
    Versions.Apart all[i].start all[i].size all[j].start all[j].size := by
  have h := sep.store hi hj ne written (fun _ => ⟨List.not_mem_nil, List.not_mem_nil⟩) lowI lowJ (off := 0) (n := all[i].size) (by omega)
  have zero : all[i].start + BitVec.ofNat 64 0 = all[i].start := BitVec.add_zero _
  rwa [zero] at h

/-- A store into the struct `b` leaves the struct `c` as it was. -/
theorem struct_beside {b c : Block} {x : Contents c.parts} {p : BitVec 64} {off size : Nat} (loc : p = b.base s + BitVec.ofNat 64 off)
    (fit : off + size ≤ b.size) (clear : Versions.Apart (b.base s) b.size (c.base s) c.size) (inside : Inside c.size c.parts)
    (mem : BlockHolds s c V x) {f : Nat → BitVec 8} (view : U = patch V p size f) : BlockHolds s c U x := by
  subst loc view
  exact mem.away (Versions.Effect.ofPatch V (b.base s + BitVec.ofNat 64 off) size f) (apart_part clear fit) inside
end CertiFFI.Card.Entry.CallSafety.Joint
end
