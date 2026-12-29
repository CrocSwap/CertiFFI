/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.WorksRules
/-! # The blocks that the caller hands over, in a form that can be said in words
In the claim `handed` may be any function. It is a premise ("this block came from the allocator, and it is not given back yet"), so whoever uses the result must be able to read it. `handedAt H [(place, size), ...]` is a list of
pointers: an argument register, or a field of 8 bytes in a struct that the header describes. `check` accepts only this form, and prints each place.
`handedAt_eq` says that the text and the definition mean the same: the block is the one at the address that stands at that place in memory at the call, and there is none for NULL or if the struct isn't there. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- One field of 8 bytes at byte `o` of a struct. -/
def Part.isPointer (o : Nat) (p : Part) : Bool := p.offset == o && p.size == 8 && p.count == 1
/-- What this field holds. -/
def fieldIn (o : Nat) : (ps : List Part) → Contents ps → Option (BitVec 64)
  | [], _ => none
  | p :: ps, x => if h : Part.isPointer o p = true then some ((x.1[0]'(by simp only [Part.isPointer, Bool.and_eq_true, beq_iff_eq] at h; omega)).setWidth 64) else fieldIn o ps x.2
/-- Is this block at `base`, does our function read it, and does it have such a field? -/
def Block.points (base : Place) (o : Nat) (b : Block) : Bool := b.place == base && (b.use == .read || b.use == .update) && b.parts.any (Part.isPointer o)
/-- The pointer at byte `o` of the struct at `base`; `none` if the struct isn't there. -/
def fieldOf (base : Place) (o : Nat) : (bs : List Block) → Ins bs → Option (BitVec 64)
  | [], _ => none
  | b :: bs, x => if Block.points base o b = true then (OrNull.option b.null x.1).bind (fieldIn o b.parts) else fieldOf base o bs x.2
def pointerIn (blocks : List Block) (args : Args) (m : Ins blocks) : Place → Option (BitVec 64)
  | .reg r => if h : r < 8 then some (args ⟨r, h⟩) else none
  | .stored base o => fieldOf base o blocks m
  | _ => none
/-- One block: its address, and how many bytes the statement asks for. -/
def blockAt (size : Nat) : Option (BitVec 64) → List (BitVec 64 × Nat) | none => [] | some a => if a = 0#64 then [] else [(a, size)]
/-- THE FORM that `check` can say in words: for each place the block to which the pointer there points. -/
def handedAt (H : Header) (places : List (Place × Nat)) : H.Seen → H.Held → List (BitVec 64 × Nat) :=
  fun x m => places.flatMap fun p => blockAt p.2 (pointerIn H.blocks x.x m.blocks p.1)
/-- Each place is an argument register or such a field, and none stands there twice. `check` asks the kernel for this. -/
def handedSound (blocks : List Block) (places : List (Place × Nat)) : Bool :=
  places.all (fun p => match p.1 with | .reg r => decide (r < 8) | .stored base o => blocks.any (Block.points base o) | _ => false) && ((places.map (·.1)).eraseDups.length == places.length)

/-! ## The two cases without a block -/
theorem blockAt_null (n : Nat) : blockAt n (some 0#64) = [] := rfl
theorem blockAt_absent (n : Nat) : blockAt n none = [] := rfl
theorem handedAt_nil (H : Header) : handedAt H [] = fun _ _ => [] := rfl

/-! ## The form and the memory -/
theorem Place.absent_zero (s : State) : ∀ p : Place, p.absent s → p.address s = 0
  | .reg _, h | .belowSP _, h | .stored _ _, h => h
  | .before p _, h | .after p _, h => ite_eq_left (Place.absent_zero s p h)
theorem fieldIn_number {V : Bytes} {base : BitVec 64} {o : Nat} : ∀ {ps : List Part} {x : Contents ps}, Memory.Holds V base ps x → ps.any (Part.isPointer o) = true →
    fieldIn o ps x = some (number V (base + BitVec.ofNat 64 o) 8)
  | [], _, _, h => by cases h
  | p :: ps, x, holds, h => by
    unfold fieldIn
    by_cases is : Part.isPointer o p = true
    · rw [dite_eq_left is]
      obtain ⟨offset, size, count, valid⟩ := p
      simp only [Part.isPointer, Bool.and_eq_true, beq_iff_eq] at is
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := is
      have here := number_of_view (holds.1 0 Nat.one_pos)
      simp only [Nat.mul_zero, Nat.add_zero] at here
      rw [here]
      exact congrArg some (BitVec.setWidth_eq _)
    · rw [dite_eq_right is]
      rw [List.any_cons, Bool.or_eq_true] at h
      exact fieldIn_number holds.2 (h.resolve_left is)
/-- `Place.address` counts a field behind NULL as NULL. -/
theorem fieldOf_address {E : Env} {s : State} {base : Place} {o : Nat} : ∀ {bs : List Block} {x : Ins bs}, All E s bs x → bs.any (Block.points base o) = true →
    ∀ n, blockAt n (fieldOf base o bs x) = blockAt n (some ((Place.stored base o).address s))
  | [], _, _, h, _ => by cases h
  | b :: bs, x, all, h, n => by
    unfold fieldOf
    by_cases is : Block.points base o b = true
    · rw [ite_eq_left is]
      simp only [Block.points, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at is
      obtain ⟨⟨rfl, use⟩, has⟩ := is
      have here := all.1
      cases e : OrNull.option b.null x.1 with
      | none =>
        rw [e] at here
        have zero : (Place.stored b.place o).address s = 0 := ite_eq_left (Place.absent_zero s _ here)
        rw [zero]; rfl
      | some y =>
        rw [e] at here
        have value : (Place.stored b.place o).address s = number (memory s) (b.place.address s + BitVec.ofNat 64 o) 8 := ite_eq_right here.some
        rw [value]
        have found := fieldIn_number (o := o) (here.read use).2.1 has
        exact congrArg (blockAt n) found
    · rw [ite_eq_right is]
      rw [List.any_cons, Bool.or_eq_true] at h
      exact fieldOf_address all.2 (h.resolve_left is) n
/-- **What `check` prints is what the claim says.** At a call with the described memory the blocks are exactly those at the addresses that stand at these places; a place that holds NULL, or lies behind NULL, gives none. -/
theorem handedAt_eq (H : Header) {places : List (Place × Nat)} (sound : handedSound H.blocks places = true) {E : Env} {s : State} {m : H.Held} (all : All E s H.blocks m.blocks) (replies : List Reply) :
    handedAt H places (H.seen s replies) m = places.flatMap fun p => if p.1.address s = 0#64 then [] else [(p.1.address s, p.2)] := by
  unfold handedAt
  have each := (Bool.and_eq_true _ _ |>.mp sound).1
  rw [List.all_eq_true] at each
  clear sound
  induction places with
  | nil => rfl
  | cons p more ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ih fun q hq => each q (List.mem_cons_of_mem _ hq)]
    refine congrArg (· ++ _) ?_
    have this := each p List.mem_cons_self
    obtain ⟨place, n⟩ := p
    cases place with
    | reg r =>
      have low : r < 8 := of_decide_eq_true this
      show blockAt n (if h : r < 8 then some (argsOf s ⟨r, h⟩) else none) = _
      rw [dite_eq_left low]; rfl
    | stored base o => exact fieldOf_address all this n
    | belowSP _ | before _ _ | after _ _ => cases this
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
