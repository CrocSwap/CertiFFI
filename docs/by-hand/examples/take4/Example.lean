/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.take4.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
/-! One call of `take4` that meets every premise, in a file that lies at 0x80000000: the bytes 1 to 7 at 0x100000001, i = 2, and the bytes 11 to 18 at 0x100000ffd. The load goes to
0x100000003, no multiple of 4. The first store goes to 0x100000fff: one byte on one page, one on the next. -/
noncomputable section
namespace OpenDoor.take4.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Platform.Linked Steps.take4
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
abbrev textAt : Nat := 0x100000001
abbrev marksAt : Nat := 0x100000ffd
/-- The bytes of both as numbers, lowest byte first. -/
abbrev text : BitVec (7 * 8) := 0x07060504030201#(7 * 8)
abbrev stored : BitVec (8 * 8) := 0x1211100f0e0d0c0b#(8 * 8)
def page (i : Nat) : BitVec 8 :=
  if 0x80000218 ≤ i ∧ i < 0x8000022c then (listing.words ((i - 0x80000218) / 4)).extractLsb' (8 * ((i - 0x80000218) % 4)) 8 else
  if textAt ≤ i ∧ i < textAt + 7 then text.extractLsb' (8 * (i - textAt)) 8 else
  if marksAt ≤ i ∧ i < marksAt + 8 then stored.extractLsb' (8 * (i - marksAt)) 8 else 0
def sites : List Nat := (List.range 5).map (0x80000218 + 4 * ·)
/-- Two pages of data, for the eight bytes lie on both sides of 0x100001000. -/
def pages : Mapping := mappingFor sites marksAt [0x100000, 0x100001]
abbrev machine : Env := outputEnv page sites home marksAt 8
abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000001).setIfInBounds 1 2).setIfInBounds 2 0x100000ffd).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x80000218#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem safe : machine.Safe := by
  apply outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ marksAt ∨ marksAt + 8 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded : Claim.Loaded (OpenDoor.take4.accessPlan base) machine [code base] :=
  OpenDoor.take4.loaded (by decide) (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000218 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x80000218) rfl checked (by decide +kernel)
theorem x0 : arg 64 first 0 = 0x100000001#64 := by decide +kernel
theorem x1 : arg 64 first 1 = 2#64 := by decide +kernel
theorem x2 : arg 64 first 2 = 0x100000ffd#64 := by decide +kernel

/-! ## The bytes at x0 -/
def numbers : List (BitVec (1 * 8)) := [1, 2, 3, 4, 5, 6, 7]
theorem textWhole : ReadOK first (memory first) 0x100000001#64 7 text :=
  readElement (d := args) pages 0x80000218#64 0x100000001 7 text rfl (by decide +kernel) (by decide +kernel)
theorem number (i : Nat) (hi : i < 7) : memory first (0x100000001#64 + BitVec.ofNat 64 i) = some (numbers[i]'hi) := by
  rw [textWhole.bytes i hi]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem givenText : ArrayGiven row machine first numbers := by
  refine ⟨trivial, ?_, ?_, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fun h => absurd rfl h⟩
  · show (arg 64 first 0).toNat + 1 * 7 ≤ 2^55
    rw [x0]; decide
  · show (arg 64 first 0).toNat % 1 = 0
    exact Nat.mod_one _
  · show (arg 64 first 0).toNat + 1 * 7 ≤ 2^55
    rw [x0]; decide
  · intro j hj
    show IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset first) (arg 64 first 0 + BitVec.ofNat 64 j)
    rw [x0]; exact textWhole.normal j hj
  · intro j hj
    show (memory first (arg 64 first 0 + BitVec.ofNat 64 j)).isSome
    rw [x0, textWhole.bytes j hj]; rfl
  · intro i hi j hj
    have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    show memory first (arg 64 first 0 + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 0) = _
    rw [x0, Nat.one_mul, BitVec.add_zero, number i hi, List.getElem?_eq_getElem hi]
    exact congrArg some (by simp)

/-! ## The bytes at x2 -/
theorem window : pages.outputOK marksAt 8 = true := by decide +kernel
theorem whole : ReadOK first (memory first) 0x100000ffd#64 8 stored :=
  readElement (d := args) pages 0x80000218#64 0x100000ffd 8 stored rfl (by decide +kernel) (by decide +kernel)
theorem writable : Access.WriteGrant machine first 0x100000ffd#64 8 := by
  have all := Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000218#64 window marksAt 8 (by decide) (by decide)
  refine ⟨⟨all.access.low, all.normal⟩, fun j hj => ?_, all.inW⟩
  show StoreAccess first (BitVec.ofNat 64 marksAt + BitVec.ofNat 64 j) 1
  rw [← BitVec.ofNat_add]
  exact (Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000218#64 window (marksAt + j) 1 (by omega) (by omega)).access
def fields : Contents marks.parts := (#v[11, 12, 13, 14, 15, 16, 17, 18], ())
theorem there : marks.base first = 0x100000ffd#64 := x2
theorem piece : ∀ k, (hk : k < 8) → stored.extractLsb' (8 * k) 8 = (fields.1[k]'hk).extractLsb' (8 * 0) 8 := by decide
theorem holds : Holds (memory first) (marks.base first) marks.parts fields := by
  refine ⟨fun k hk j hj => ?_, trivial⟩
  have hk : k < 8 := hk
  have hj : j < 1 := hj
  obtain rfl : j = 0 := by omega
  show memory first (marks.base first + BitVec.ofNat 64 (0 + 1 * k) + BitVec.ofNat 64 0) = _
  rw [there, Nat.zero_add, Nat.one_mul, BitVec.add_zero, whole.bytes k hk]
  exact congrArg some (piece k hk)
theorem given : BlockGiven marks machine first fields := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, holds, valid_free _ (by decide) _⟩, fun _ => by rw [there]; exact writable⟩
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; exact ⟨⟨whole.low, whole.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, whole.bytes j hj⟩⟩

def held : header.Held := ⟨(fields, ()), (numbers, ()), (), (), (), (), ()⟩
theorem apart (meet : List (Nat × Nat × Meet)) (w : Bool) : ApartAll meet [(⟨true, below first 0, 0⟩ : Area), ⟨true, arg 64 first 2, 8⟩, ⟨w, arg 64 first 0, 1 * 7⟩] := by
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
  · exact .inr (.inl fun _ _ => Nat.zero_le _)
  · refine .inr (.inl ?_)
    show Versions.Apart (arg 64 first 2) 8 (arg 64 first 0) 7
    rw [x0, x2]; unfold Versions.Apart; decide
theorem inputs (g : Vector (BitVec 64) 31) : ∀ w ∈ header.inputs, w.ok g := by
  intro w hw
  have ok : ∀ w ∈ header.inputs, w.valid = [] := by decide
  exact .inl (ok w hw)
theorem call : Joint.Example header .anywhere true none none () allowed (fun _ _ => 0) 0 (exactly value) := by
  refine ⟨base, OpenDoor.take4.accessPlan base, machine, first, Own.none, (), held, ⟨by decide, by decide⟩, loaded, safe, det checked, entered, by decide, by decide +kernel, ⟨[], _, fun _ => rfl, rfl, trivial⟩,
    nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, inputs _, ⟨given, trivial⟩, ⟨givenText, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩, ?_, by decide +kernel, fun h => absurd rfl h, rfl, apart _ _,
    fun _ => ?_, nofun, apart _ _, nofun, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; decide⟩
  · show (arg 64 first 1).toNat + 4 ≤ 7
    rw [x1]; decide
  · unfold Header.Small; decide +kernel
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · show 0 < 8; decide
    · cases List.mem_singleton.mp ha
      show 0 < 1 * 7; decide
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · show 2^32 ≤ (arg 64 first 2).toNat
      rw [x2]; decide
    · cases List.mem_singleton.mp ha
      show 2^32 ≤ (arg 64 first 0).toNat
      rw [x0]; decide
  · show 8 + (1 * 7 + 0) < 2^32; decide
  · simp [Long, held, numbers]
/-- The answer is the number in the bytes 3, 4, 5, 6. The bytes 13, 14, 16 and 17 became 0. -/
theorem answer : value (header.seen first) held = .returns ⟨0x06050403#32, (), ⟨((#v[11, 12, 0, 0, 15, 0, 0, 18], ()), ()), ((), ()), (), (), (), ()⟩, []⟩ := by
  show End.returns _ = _
  have a : ((header.seen first).x 1).toNat = 2 := by show (arg 64 first 1).toNat = 2; rw [x1]; rfl
  rw [a]; rfl
/-- The load is at no multiple of 4; the first store is at no multiple of 2, and its two bytes lie on two pages. -/
theorem places : 0x100000003 % 4 ≠ 0 ∧ 0x100000fff % 2 ≠ 0 ∧ 0x100000fff / 4096 ≠ (0x100000fff + 1) / 4096 := by decide
end OpenDoor.take4.Example

namespace OpenDoor.take4
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- THE STATEMENT, for every load address, every pointer and every length for which the four bytes are there, and its certificate. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => exactly value) where
  sound := sound
  settled := nofun
  fair _ := trivial
  outside _ _ _ := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned _ _ _ := named
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.call⟩
  leaves i := i.elim0
  pointers _ _ h := nomatch h
  works := works
/-- One ordinary call meets every condition. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => exactly value) := result
end OpenDoor.take4
end
