/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.read6.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
/-! One call of `read6` that meets every premise, in a file that lies at 0x80000000: the bytes 1, 2, 3, 4, 5, 6 at 0x100000fff, the last byte of a page. Both loads have an odd address. Then the whole certificate. -/
noncomputable section
namespace OpenDoor.read6.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Platform.Linked Steps.read6
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
abbrev dataAt : Nat := 0x100000fff
/-- The 6 bytes as one number, lowest byte first. -/
abbrev stored : BitVec (6 * 8) := 0x060504030201#(6 * 8)
def page (i : Nat) : BitVec 8 :=
  if 0x80000218 ≤ i ∧ i < 0x80000228 then (listing.words ((i - 0x80000218) / 4)).extractLsb' (8 * ((i - 0x80000218) % 4)) 8 else
  if dataAt ≤ i ∧ i < dataAt + 6 then stored.extractLsb' (8 * (i - dataAt)) 8 else 0
def sites : List Nat := (List.range 4).map (0x80000218 + 4 * ·)
/-- Two pages of data, for the bytes lie on both sides of 0x100001000. -/
def pages : Mapping := mappingFor sites dataAt [0x100000, 0x100001]
abbrev machine : Env := imageEnv page sites home
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100000fff).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x80000218#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem safe : machine.Safe := Platform.Linked.safe checked
theorem loaded : Claim.Loaded (OpenDoor.read6.accessPlan base) machine [code base] :=
  OpenDoor.read6.loaded (by decide) (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000218 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x80000218) rfl checked (by decide +kernel)
theorem x0 : arg 64 first 0 = 0x100000fff#64 := by decide +kernel

/-! ## The bytes -/
def numbers : List (BitVec (1 * 8)) := [1, 2, 3, 4, 5, 6]
theorem whole : ReadOK first (memory first) 0x100000fff#64 6 stored :=
  readElement (d := args) pages 0x80000218#64 0x100000fff 6 stored rfl (by decide +kernel) (by decide +kernel)
theorem number (i : Nat) (hi : i < 6) : memory first (0x100000fff#64 + BitVec.ofNat 64 i) = some (numbers[i]'hi) := by
  rw [whole.bytes i hi]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem given : ArrayGiven row machine first numbers := by
  refine ⟨rfl, ?_, ?_, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fun h => absurd rfl h⟩
  · show (arg 64 first 0).toNat + 1 * 6 ≤ 2^55
    rw [x0]; decide
  · show (arg 64 first 0).toNat % 1 = 0
    exact Nat.mod_one _
  · show (arg 64 first 0).toNat + 1 * 6 ≤ 2^55
    rw [x0]; decide
  · intro j hj
    show IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset first) (arg 64 first 0 + BitVec.ofNat 64 j)
    rw [x0]; exact whole.normal j hj
  · intro j hj
    show (memory first (arg 64 first 0 + BitVec.ofNat 64 j)).isSome
    rw [x0, whole.bytes j hj]; rfl
  · intro i hi j hj
    have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    show memory first (arg 64 first 0 + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 0) = _
    rw [x0, Nat.one_mul, BitVec.add_zero, number i hi, List.getElem?_eq_getElem hi]
    exact congrArg some (by simp)

def held : header.Held := ⟨(), (numbers, ()), (), (), (), (), ()⟩
theorem apart (s : State) (a : Area) (meet : List (Nat × Nat × Meet)) : ApartAll meet [⟨true, below s 0, 0⟩, a] := by
  intro i j hi hj lt
  have two : j < 2 := hj
  obtain rfl : i = 0 := by omega
  exact .inr (.inl fun _ _ => Nat.zero_le _)
theorem inputs (g : Vector (BitVec 64) 31) : ∀ w ∈ header.inputs, w.ok g := by
  intro w hw
  have ok : ∀ w ∈ header.inputs, w.valid = [] := by decide
  exact .inl (ok w hw)
theorem call : Joint.Example header .anywhere true none none () allowed (fun _ _ => 0) 0 (exactly value) := by
  refine ⟨base, OpenDoor.read6.accessPlan base, machine, first, Own.none, (), held, ⟨by decide, by decide⟩, loaded, safe, det checked, entered, by decide, by decide +kernel, ⟨[], _, fun _ => rfl, rfl, trivial⟩,
    nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, inputs _, trivial, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩, trivial, by decide +kernel, fun h => absurd rfl h, rfl, apart _ _ _,
    fun _ => ?_, nofun, apart _ _ _, nofun, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; decide⟩
  · unfold Header.Small; decide +kernel
  · intro a ha
    cases List.mem_singleton.mp ha
    show 0 < 1 * 6; decide
  · intro a ha
    cases List.mem_singleton.mp ha
    show 2^32 ≤ (arg 64 first 0).toNat
    rw [x0]; decide
  · show 1 * 6 + 0 < 2^32; decide
  · simp [Long, held, numbers]
/-- The answer is 0x0201 + 0x06050403. -/
theorem answer : value (header.seen first) held = .returns ⟨0x06050604#32, (), ⟨(), ((), ()), (), (), (), ()⟩, []⟩ := by
  have a : (numberFrom numbers 0 2).setWidth 32 + numberFrom numbers 2 4 = 0x06050604#32 := by decide +kernel
  show End.returns _ = _
  exact congrArg (fun r : BitVec 32 => (End.returns ⟨r, (), ⟨(), ((), ()), (), (), (), ()⟩, []⟩ : End header)) a
/-- Neither load has an address that is a multiple of its size, and the two bytes of the first lie on two pages. -/
theorem places : 0x100000fff % 2 ≠ 0 ∧ 0x100001001 % 4 ≠ 0 ∧ 0x100000fff / 4096 ≠ 0x100001000 / 4096 := by decide
end OpenDoor.read6.Example

namespace OpenDoor.read6
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- THE STATEMENT, for every load address and every pointer, and its certificate. -/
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
end OpenDoor.read6
end
