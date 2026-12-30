/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.RoomFor.Example
/-! WRONG CASES for the steps between known functions beside an allocator. For 1, 3 and 4 a theorem shows that what the rule asks, or what the statement says, is false. For 2 (`not_back`) a theorem shows that the two addresses differ, so the rule's premise can't hold.
1. `lost_room` in room_for.c is the same function, but its `size_only` jumps 4 bytes further, behind the `add` of `plus_one`; it would ask for one byte too few. `heapRest_own_jump` asks that the jump goes to the first instruction (`tailOK`), and there it doesn't.
2. The RET: `heapRest_own_ret` asks that x30 holds the address behind the BL. With what `size` had in x30 before its `ldp` it is another place.
3. The BL: if an assumed function began at our own BL, the step would run into it. The premise `away` is false then, and so is `NoFar`.
4. A statement that promises one byte more than was asked for. -/
noncomputable section
namespace CertiFFI.Card.Tests.RoomFor.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000

/-- `size_only` stands at 0x10000874, with the same five words as `size` but for the last one, `b plus_one + 4` at 0x10000884. -/
def shortText : Listing.Text := { Size.listing with
  words := fun i => if i = 4 then (Listing.Op.jump 2).encode else Size.listing.words i
  op := fun i => if i = 4 then .jump 2 else Size.listing.op i }
/-- objdump shows the word 14000002 there. -/
theorem short_word : (Listing.Op.jump 2).encode = 0x14000002#32 := by decide +kernel
/-- 1. It lands at the `ret`, not at the `add`: no last jump to `plus_one`. -/
theorem jump_too_far : KnownCall.tailOK 0x10000874 shortText 4 (Layout.pc PlusOne.code.pc PlusOne.code.text 0) = false := by decide +kernel
theorem lands_at_ret : KnownCall.tailOK 0x10000874 shortText 4 (Layout.pc PlusOne.code.pc PlusOne.code.text 1) = true := by decide +kernel
/-- The right one, for comparison. -/
theorem jump_right : KnownCall.tailOK Size.code.pc Size.code.text 4 (Layout.pc PlusOne.code.pc PlusOne.code.text 0) = true := by decide +kernel

/-- 2. Behind the call of `length` x30 is the address of `size`'s own `ldp`. Without the `ldp` the RET of `plus_one` would go there, and not into `room_for`. -/
theorem not_back : sizeAt 3 ≠ at_ 3 := by decide +kernel

/-- 3. An allocator that begins at the BL of `room_for`: what `heapRest_own_bl` asks is false. -/
def onOurCall : Assumption := { malloc with entry := .at_ 0x10000838 }
theorem not_away (s : State) (own : Own) : ¬ ([onOurCall.far 0 own s].any (·.outside.allocates) = true → ∀ f ∈ [onOurCall.far 0 own s], at_ 2 ≠ f.target) := fun away =>
  away rfl _ (List.mem_singleton.mpr rfl) (show at_ 2 = 0 + BitVec.ofNat 64 0x10000838 by decide +kernel)
/-- And the plan has a row there, so `NoFar` fails as well. -/
theorem not_far (s : State) (own : Own) : ¬ NoFar Example.plan [onOurCall.far 0 own s] := fun apart =>
  apart _ (List.mem_singleton.mpr rfl) _ ((congrArg Example.plan (show 0 + BitVec.ofNat 64 0x10000838 = at_ 2 by decide +kernel)).trans (Example.loaded.1.planAt 2 (by decide)))

/-- 4. `malloc` was asked for `n` bytes. Then nobody can hand on a block of `n + 1`. -/
theorem one_byte_more {h : History} {t : State} {V : Bytes} {p : BitVec 64} {n : Nat} (news : header.news h = [(p, n)]) :
    ¬ header.Tells [] h t V [⟨p, List.replicate (n + 1) none⟩] [] := by
  unfold Header.Tells
  rw [show header.allocates = true by rfl, news]
  intro told
  have same := told.1
  simp at same
end CertiFFI.Card.Tests.RoomFor.Wrong
end
