/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHanded
/-! # Blocks that the caller hands over, but for a buffer inside a struct
Many structs hold a pointer that leads either to a block of its own or to a small buffer in the struct itself. Only the first kind may be given back. `handedUnless H places buts` is `handedAt H places` without the pointers that lead into such a buffer:
an entry `(place, struct, n)` of `buts` says "the pointer at `place` doesn't count if it is the address of byte `n` of the struct to which `struct` points". `handedUnless_eq` says that the text and the definition mean the same. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Does this entry take away the pointer `a` at `p`? If the struct isn't there it takes nothing away. -/
def leadsInto (blocks : List Block) (args : Args) (m : Ins blocks) (p : Place) (a : BitVec 64) (b : Place × Place × Nat) : Bool :=
  b.1 == p && match pointerIn blocks args m b.2.1 with | none => false | some at_ => at_ != 0#64 && a == at_ + BitVec.ofNat 64 b.2.2
def handedUnless (H : Header) (places : List (Place × Nat)) (buts : List (Place × Place × Nat)) : H.Seen → H.Held → List (BitVec 64 × Nat) :=
  fun x m => places.flatMap fun p => match pointerIn H.blocks x.x m.blocks p.1 with
    | none => []
    | some a => if buts.any (leadsInto H.blocks x.x m.blocks p.1 a) then [] else blockAt p.2 (some a)
/-- As `handedSound`; each entry of `buts` speaks of a place in the list, and its struct is one of the header's, with byte `n` inside. `check` asks the kernel for this. -/
def unlessSound (blocks : List Block) (places : List (Place × Nat)) (buts : List (Place × Place × Nat)) : Bool :=
  handedSound blocks places && buts.all fun b => (places.map (·.1)).contains b.1 && (handedSound blocks [(b.2.1, 0)]) && blocks.any fun k => k.place == b.2.1 && decide (b.2.2 < k.size)

theorem handedUnless_nil (H : Header) (places : List (Place × Nat)) : handedUnless H places [] = handedAt H places := by
  funext x m
  refine congrArg (places.flatMap ·) (funext fun p => ?_)
  cases pointerIn H.blocks x.x m.blocks p.1 <;> rfl

/-- What stands at a place that the header describes: nothing if the struct isn't there, and then the address counts as 0. -/
theorem pointerIn_address {E : Env} {s : State} {blocks : List Block} {m : Ins blocks} (all : All E s blocks m) {p : Place} (ok : handedSound blocks [(p, 0)] = true) :
    (pointerIn blocks (argsOf s) m p = none ∧ p.address s = 0#64) ∨ pointerIn blocks (argsOf s) m p = some (p.address s) := by
  have this := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).1 _ (List.mem_singleton_self _)
  cases p with
  | reg r => exact .inr (dite_eq_left (of_decide_eq_true this))
  | stored base o =>
    have e := fieldOf_address all (Bool.and_eq_true _ _ |>.mp this).2 0
    show (fieldOf base o blocks m = none ∧ _) ∨ fieldOf base o blocks m = _
    revert e
    generalize (Place.stored base o).address s = z
    cases fieldOf base o blocks m with
    | none =>
      intro e
      by_cases zero : z = 0#64
      · exact .inl ⟨rfl, zero⟩
      · simp [blockAt, zero] at e
    | some a =>
      intro e
      by_cases za : a = 0#64 <;> by_cases zz : z = 0#64 <;> simp_all [blockAt]
  | start _ | thread _ | belowSP _ | before _ _ | after _ _ | plus _ _ _ _ => cases this
/-- **What `check` prints is what the claim says.** The blocks are those at the addresses that stand at these places, without NULL and without each pointer that is the address of the named byte of a struct that is there. -/
theorem handedUnless_eq (H : Header) {places : List (Place × Nat)} {buts : List (Place × Place × Nat)} (sound : unlessSound H.blocks places buts = true) {E : Env} {s : State} {m : H.Held} (all : All E s H.blocks m.blocks) (replies : List Reply) :
    handedUnless H places buts (H.seen s replies) m = places.flatMap fun p =>
      if p.1.address s = 0#64 ∨ ∃ b ∈ buts, b.1 = p.1 ∧ b.2.1.address s ≠ 0#64 ∧ p.1.address s = b.2.1.address s + BitVec.ofNat 64 b.2.2 then [] else [(p.1.address s, p.2)] := by
  obtain ⟨good, each⟩ := Bool.and_eq_true _ _ |>.mp sound
  have one : ∀ p ∈ places, handedSound H.blocks [(p.1, 0)] = true := fun p mem => by
    have this := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp good).1 p mem
    exact (Bool.and_eq_true _ _).mpr ⟨by simpa using this, rfl⟩
  have buts_ : ∀ b ∈ buts, handedSound H.blocks [(b.2.1, 0)] = true := fun b mem => by
    have this := List.all_eq_true.mp each b mem
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  unfold handedUnless
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun p mem => ?_)
  show (match pointerIn H.blocks (argsOf s) m.blocks p.1 with | none => [] | some a => if buts.any (leadsInto H.blocks (argsOf s) m.blocks p.1 a) then [] else blockAt p.2 (some a)) = _
  rcases pointerIn_address all (one p mem) with ⟨e, zero⟩ | e
  · rw [e, ite_eq_left (.inl zero)]
  · rw [e]
    have same : buts.any (leadsInto H.blocks (argsOf s) m.blocks p.1 (p.1.address s)) = true ↔ ∃ b ∈ buts, b.1 = p.1 ∧ b.2.1.address s ≠ 0#64 ∧ p.1.address s = b.2.1.address s + BitVec.ofNat 64 b.2.2 := by
      rw [List.any_eq_true]
      refine exists_congr fun b => and_congr_right fun mb => ?_
      unfold leadsInto
      rw [Bool.and_eq_true, beq_iff_eq]
      refine and_congr_right fun _ => ?_
      rcases pointerIn_address all (buts_ b mb) with ⟨e, zero⟩ | e
      · rw [e]; simp [zero]
      · rw [e]; simp
    dsimp only
    by_cases into : buts.any (leadsInto H.blocks (argsOf s) m.blocks p.1 (p.1.address s)) = true
    · rw [ite_eq_left into, ite_eq_left (.inr (same.mp into))]
    · rw [ite_eq_right into]
      by_cases zero : p.1.address s = 0#64
      · exact (ite_eq_left zero).trans (ite_eq_left (.inl zero)).symm
      · exact (ite_eq_right zero).trans (ite_eq_right fun x => x.elim zero fun y => into (same.mpr y)).symm
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
