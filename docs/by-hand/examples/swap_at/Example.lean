/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.swap_at.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `swap_at` that meets every premise, in a file that lies at 0x80000000: five elements 1, 2, 3, 4, 5 at 2^32, place 2, new element 9. Then the whole certificate. -/
noncomputable section
namespace OpenDoor.swap_at.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Platform.Linked Steps.swap_at
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
abbrev dataAt : Nat := 0x100000000
def page (i : Nat) : BitVec 8 :=
  if 0x80000260 ≤ i ∧ i < 0x80000270 then (listing.words ((i - 0x80000260) / 4)).extractLsb' (8 * ((i - 0x80000260) % 4)) 8 else
  if dataAt ≤ i ∧ i < dataAt + 20 ∧ i % 4 = 0 then BitVec.ofNat 8 ((i - dataAt) / 4 + 1) else 0
def sites : List Nat := (List.range 4).map (0x80000260 + 4 * ·)
def pages : Mapping := mappingFor sites dataAt [0x100000]
abbrev machine : Env := outputEnv page sites home dataAt 20
abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 2).setIfInBounds 2 9).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x80000260#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem safe : machine.Safe := by
  apply outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 20 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded : Claim.Loaded (OpenDoor.swap_at.accessPlan base) machine [code base] :=
  OpenDoor.swap_at.loaded (by decide) (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000260 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x80000260) rfl checked (by decide +kernel)
theorem x0 : arg 64 first 0 = 0x100000000#64 := by decide +kernel
theorem x1 : arg 64 first 1 = 2#64 := by decide +kernel

/-! ## The array -/
def numbers : List (BitVec (4 * 8)) := [1, 2, 3, 4, 5]
theorem writable : Access.WriteGrant machine first 0x100000000#64 20 := by
  have window : pages.outputOK dataAt 20 = true := by decide +kernel
  have whole := Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000260#64 window dataAt 20 (by decide) (by decide)
  refine ⟨⟨whole.access.low, whole.normal⟩, fun j hj => ?_, whole.inW⟩
  show StoreAccess first (BitVec.ofNat 64 dataAt + BitVec.ofNat 64 j) 1
  rw [← BitVec.ofNat_add]
  exact (Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000260#64 window (dataAt + j) 1 (by omega) (by omega)).access
theorem number (i : Nat) (hi : i < 5) : ReadOK first (memory first) (0x100000000#64 + BitVec.ofNat 64 (4 * i)) 4 (numbers[i]'hi) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact readElement (d := args) pages 0x80000260#64 0x100000000 4 1 rfl (by decide +kernel) (by decide +kernel)
  · exact readElement (d := args) pages 0x80000260#64 0x100000004 4 2 rfl (by decide +kernel) (by decide +kernel)
  · exact readElement (d := args) pages 0x80000260#64 0x100000008 4 3 rfl (by decide +kernel) (by decide +kernel)
  · exact readElement (d := args) pages 0x80000260#64 0x10000000c 4 4 rfl (by decide +kernel) (by decide +kernel)
  · exact readElement (d := args) pages 0x80000260#64 0x100000010 4 5 rfl (by decide +kernel) (by decide +kernel)
theorem given : ArrayGiven row machine first numbers := by
  refine ⟨trivial, ?_, ?_, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fun _ => ?_⟩
  · show (arg 64 first 0).toNat + 4 * 5 ≤ 2^55
    rw [x0]; decide
  · show (arg 64 first 0).toNat % 4 = 0
    rw [x0]; decide
  · show (arg 64 first 0).toNat + 4 * 5 ≤ 2^55
    rw [x0]; decide
  · intro j hj
    show IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset first) (arg 64 first 0 + BitVec.ofNat 64 j)
    rw [x0]; exact writable.normal j hj
  · intro j hj
    have hj : j < 20 := hj
    show (memory first (arg 64 first 0 + BitVec.ofNat 64 j)).isSome
    have b := (number (j / 4) (by omega)).bytes (j % 4) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at b
    rw [x0, b]; rfl
  · intro i hi j hj
    show memory first (arg 64 first 0 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) = _
    rw [x0, (number i hi).bytes j hj, List.getElem?_eq_getElem hi]; rfl
  · show Access.WriteGrant machine first (arg 64 first 0) (4 * 5)
    rw [x0]; exact writable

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
  refine ⟨base, OpenDoor.swap_at.accessPlan base, machine, first, Own.none, (), held, ⟨by decide, by decide⟩, loaded, safe, det checked, entered, by decide, by decide +kernel, ⟨[], _, fun _ => rfl, rfl, trivial⟩,
    nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, inputs _, trivial, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩, ?_, by decide +kernel, fun h => absurd rfl h, rfl, apart _ _ _,
    fun _ => ?_, nofun, apart _ _ _, nofun, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; decide⟩
  · show (arg 64 first 1).toNat < 5
    rw [x1]; decide
  · unfold Header.Small; decide +kernel
  · intro a ha
    cases List.mem_singleton.mp ha
    show 0 < 4 * 5; decide
  · intro a ha
    cases List.mem_singleton.mp ha
    show 2^32 ≤ (arg 64 first 0).toNat
    rw [x0]; decide
  · show 4 * 5 + 0 < 2^32; decide
  · simp [Long, held, numbers]
/-- The answer of the example is 3, and 9 stands at place 2 afterwards. -/
theorem answer : value (header.seen first) held = .returns ⟨3#32, (), ⟨(), ([1, 2, 9, 4, 5], ()), (), (), (), ()⟩, []⟩ := by
  show End.returns _ = _
  have a : ((header.seen first).x 1).toNat = 2 := by show (arg 64 first 1).toNat = 2; rw [x1]; rfl
  have b : (header.seen first).x 2 = 9#64 := by decide +kernel
  rw [a, b]; rfl
end OpenDoor.swap_at.Example

namespace OpenDoor.swap_at
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- THE STATEMENT, for every load address and every length for which place i exists, and its certificate. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => exactly value) where
  sound := sound
  settled := nofun
  fair _ := trivial
  outside _ _ _ := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned _ _ _ := (by decide +kernel : alignedIn header.coded header.arrays (code 0) [] = true)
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
end OpenDoor.swap_at
end
