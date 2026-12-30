/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.clear2.Example
import CertiFFI.Card.Entry.ReturnedAgreement
/-! A STORE ACROSS THE BORDER of two areas that the header names. `clear2` clears `have` and `next` with one store of 8 bytes. Here a statement says of the same code that the first 16 bytes, `have` among them, are only read, and that only the
last 8 bytes, `next` among them, are changed. The store then has four bytes in each of the two areas. The record of the run takes such a store, for it only asks that each byte lies in some named area. But the statement is false: `refuted` shows it
for the call of Example.lean, whatever the statement says about the end. -/
noncomputable section
namespace OpenDoor.clear2.Border
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep OpenDoor.clear2.Example
open Platform.Linked (det)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- first, size and have: only read. -/
abbrev top : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩], .read, false, false⟩
/-- next and the padding: may change. -/
abbrev bottom : Block := ⟨.after (.reg 0) 16, 8, 8, [⟨0, 4, 1, []⟩], .update, false, false⟩
abbrev wrong : Header := { code := code, blocks := [top, bottom], free18 := true, kept := 18, answer := .void, unalignedStores := [(0, 0)] }
/-- The header itself is in order: neither `sound` nor the check of the alignments sees anything. -/
theorem in_order : wrong.sound 0 = true ∧ alignedBoth wrong.unalignedLoads wrong.unalignedStores wrong.coded wrong.arrays (code 0) [] = true := by decide +kernel

theorem second : bottom.base first = BitVec.ofNat 64 0x100001000 := by
  show (if arg 64 first 0 = 0 then 0 else arg 64 first 0 + BitVec.ofNat 64 16) = _
  rw [x0]; decide
theorem top_given : BlockGiven top machine first (#v[7#64], #v[8#32], #v[9#32], ()) := by
  have at_ : top.base first = BitVec.ofNat 64 0x100000ff0 := x0
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field holds0 (Holds.field holds1 (Holds.field holds2 trivial))), valid_free _ (by decide) _⟩, fun h => absurd rfl h⟩
  · rw [at_]; decide
  · rw [at_]; decide
  · rw [at_]; decide
  · rw [at_]
    exact ⟨⟨by decide, fun j hj => whole.normal j (Nat.lt_of_lt_of_le hj (by decide))⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, whole.bytes j (Nat.lt_of_lt_of_le hj (by decide))⟩⟩
theorem bottom_given : BlockGiven bottom machine first (#v[10#32], ()) := by
  have read := Platform.Linked.readElement (d := args) pages 0x80000250#64 0x100001000 8 10#64 rfl (by decide +kernel) (by decide +kernel)
  have all := Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000250#64 window 0x100001000 8 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field ?_ trivial, valid_free _ (by decide) _⟩, fun _ => ?_⟩
  · rw [second]; decide
  · rw [second]; decide
  · rw [second]; decide
  · rw [second]; exact ⟨⟨read.low, read.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, read.bytes j hj⟩⟩
  · rw [second, ← BitVec.ofNat_add]
    exact (Platform.Linked.readElement (d := args) pages 0x80000250#64 0x100001000 4 10#32 rfl (by decide +kernel) (by decide +kernel)).bytes
  · rw [second]
    refine ⟨⟨all.access.low, all.normal⟩, fun j hj => ?_, all.inW⟩
    have hj : j < 8 := hj
    rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000250#64 window (0x100001000 + j) 1 (by have : dataAt = 0x100000ff0 := rfl; omega) (by have : dataAt = 0x100000ff0 := rfl; omega)).access
def halves : wrong.Held := ⟨((#v[7#64], #v[8#32], #v[9#32], ()), (#v[10#32], ()), ()), (), (), (), (), (), ()⟩
theorem halves_apart : ApartAll [] [⟨true, below first 0, 0⟩, ⟨false, top.base first, 16⟩, ⟨true, bottom.base first, 8⟩] := by
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
  · exact .inr (.inl fun _ _ => Nat.zero_le _)
  · refine .inr (.inl ?_)
    show Versions.Apart (top.base first) 16 (bottom.base first) 8
    rw [second, show top.base first = BitVec.ofNat 64 0x100000ff0 from x0]
    unfold Versions.Apart
    decide +kernel

/-- The byte at 12, the first of `have`. -/
abbrev byte12 : BitVec 64 := BitVec.ofNat 64 0x100000ffc
theorem low12 : IsaWitness.Release.Export.KitMem.Untagged byte12 := by show byte12.toNat < 2^55; decide
/-- What the code really does, from the true statement: it clears the byte. -/
theorem clears : ∃ n t, Run machine n first t ∧ t.regs._PC = machine.ret ∧ memory t byte12 = some 0#8 := by
  have done := (works () base (by decide) (by decide)).2 _ machine first Example.loaded safe (det checked) entered Own.none () held
    ⟨nofun, trivial, nofun, ⟨nofun, nofun, trivial, trivial, inputs _, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, fun h => absurd rfl h, apart _ _ _, nofun, nofun, nofun, nofun⟩
  obtain ⟨n, t, moved, _, stop, _, e, rfl, _, g, V, _, snap, _, _, _, _, _, _, _, left⟩ := done (by decide) (by decide +kernel)
  refine ⟨n, t, moved, stop, (snap.2.2.2.2 byte12 low12).trans ?_⟩
  have block : WrittenBlock first row V (cleared fields) := left.1.1
  have byte := block.1.2.2.1 0 (by decide) 0 (by decide)
  rw [there] at byte
  exact byte
/-- What the wrong statement says, whatever stands in `value`: the byte is as before, 9. -/
theorem keeps {value : wrong.Seen → wrong.Held → End wrong → Prop} (claim : WorksJoint wrong () base (fun _ _ => True) (fun _ _ => 0) none value) :
    ∃ n t, Run machine n first t ∧ t.regs._PC = machine.ret ∧ memory t byte12 = some 9#8 := by
  have done := claim.2 _ machine first Example.loaded safe (det checked) entered Own.none () halves
    ⟨nofun, trivial, nofun, ⟨nofun, nofun, trivial, trivial, inputs _, ⟨top_given, bottom_given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, fun h => absurd rfl h, halves_apart, nofun, nofun, nofun, nofun⟩
  obtain ⟨n, t, moved, _, stop, _, e, _, _, holds⟩ := done (by decide) (by decide +kernel)
  refine ⟨n, t, moved, stop, ?_⟩
  have before : memory first byte12 = some 9#8 := by
    have b := holds2 0 (by decide)
    rw [there] at b
    exact b
  match e, holds with
  | .returns _ _ _, ⟨g, V, _, snap, _, _, _, _, _, _, others, _⟩ =>
    refine ((snap.2.2.2.2 byte12 low12).trans (others byte12 fun a ha w => ?_)).trans before
    rcases List.mem_cons.mp ha with rfl | ha
    · exact fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact absurd w (by decide)
    obtain rfl := List.mem_singleton.mp ha
    show ¬ bytes (bottom.base first) 8 byte12
    rw [second]
    rintro ⟨i, hi, eq⟩
    have := congrArg BitVec.toNat eq
    simp [BitVec.toNat_add] at this
    omega
  | .leaves i _ _ _ _, _ => exact i.elim0
  | .asks k _, _ => exact k.elim0
/-- THE STATEMENT IS FALSE, for every `value`: from one state there is only one run to the return, and the byte can't be 0 and 9. -/
theorem refuted (value : wrong.Seen → wrong.Held → End wrong → Prop) : ¬ WorksJoint wrong () base (fun _ _ => True) (fun _ _ => 0) none value := by
  intro claim
  obtain ⟨_, t, moved, stop, zero⟩ := clears
  obtain ⟨_, u, moved', stop', nine⟩ := keeps claim
  obtain rfl : t = u := (terminalAgreement (OSWitness.Standard.v1QuietK 0 0) moved moved' stop stop').1
  exact absurd (zero.symm.trans nine) (by decide)
end OpenDoor.clear2.Border
end
