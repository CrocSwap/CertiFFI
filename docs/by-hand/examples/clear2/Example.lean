/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.clear2.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
/-! One call of `clear2` that meets every premise, in a file that lies at 0x80000000: the struct 7, 8, 9, 10 at 0x100000ff0. The store of 8 bytes goes to 0x100000ffc: four bytes on one page, four on the next. Then the whole certificate. -/
noncomputable section
namespace OpenDoor.clear2.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Platform.Linked Steps.clear2
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
abbrev dataAt : Nat := 0x100000ff0
/-- The 24 bytes as one number, lowest byte first. -/
abbrev stored : BitVec (24 * 8) := 0x0000000a00000009000000080000000000000007#(24 * 8)
def page (i : Nat) : BitVec 8 :=
  if 0x80000250 ≤ i ∧ i < 0x80000258 then (listing.words ((i - 0x80000250) / 4)).extractLsb' (8 * ((i - 0x80000250) % 4)) 8 else
  if dataAt ≤ i ∧ i < dataAt + 24 then stored.extractLsb' (8 * (i - dataAt)) 8 else 0
def sites : List Nat := (List.range 2).map (0x80000250 + 4 * ·)
/-- Two pages of data, for the bytes lie on both sides of 0x100001000. -/
def pages : Mapping := mappingFor sites dataAt [0x100000, 0x100001]
abbrev machine : Env := outputEnv page sites home dataAt 24
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100000ff0).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x80000250#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem safe : machine.Safe := by
  apply outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 24 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded : Claim.Loaded (OpenDoor.clear2.accessPlan base) machine [code base] :=
  OpenDoor.clear2.loaded (by decide) (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000250 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x80000250) rfl checked (by decide +kernel)
theorem x0 : arg 64 first 0 = 0x100000ff0#64 := by decide +kernel

/-! ## The struct -/
theorem window : pages.outputOK dataAt 24 = true := by decide +kernel
theorem whole : ReadOK first (memory first) 0x100000ff0#64 24 stored :=
  readElement (d := args) pages 0x80000250#64 0x100000ff0 24 stored rfl (by decide +kernel) (by decide +kernel)
theorem writable : Access.WriteGrant machine first 0x100000ff0#64 24 := by
  have all := Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000250#64 window dataAt 24 (by decide) (by decide)
  refine ⟨⟨all.access.low, all.normal⟩, fun j hj => ?_, all.inW⟩
  show StoreAccess first (BitVec.ofNat 64 dataAt + BitVec.ofNat 64 j) 1
  rw [← BitVec.ofNat_add]
  exact (Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000250#64 window (dataAt + j) 1 (by omega) (by omega)).access
/-- first = 7, size = 8, have = 9, next = 10. -/
def fields : Contents row.parts := (#v[7#64], #v[8#32], #v[9#32], #v[10#32], ())
theorem there : row.base first = BitVec.ofNat 64 0x100000ff0 := x0
theorem holds0 : Versions.wordView (memory first) (row.base first + BitVec.ofNat 64 0) 8 7#64 := by
  rw [there, ← BitVec.ofNat_add]
  exact (readElement (d := args) pages 0x80000250#64 0x100000ff0 8 7#64 rfl (by decide +kernel) (by decide +kernel)).bytes
theorem holds1 : Versions.wordView (memory first) (row.base first + BitVec.ofNat 64 8) 4 8#32 := by
  rw [there, ← BitVec.ofNat_add]
  exact (readElement (d := args) pages 0x80000250#64 0x100000ff8 4 8#32 rfl (by decide +kernel) (by decide +kernel)).bytes
theorem holds2 : Versions.wordView (memory first) (row.base first + BitVec.ofNat 64 12) 4 9#32 := by
  rw [there, ← BitVec.ofNat_add]
  exact (readElement (d := args) pages 0x80000250#64 0x100000ffc 4 9#32 rfl (by decide +kernel) (by decide +kernel)).bytes
theorem holds3 : Versions.wordView (memory first) (row.base first + BitVec.ofNat 64 16) 4 10#32 := by
  rw [there, ← BitVec.ofNat_add]
  exact (readElement (d := args) pages 0x80000250#64 0x100001000 4 10#32 rfl (by decide +kernel) (by decide +kernel)).bytes
theorem given : BlockGiven row machine first fields := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field holds0 (Holds.field holds1 (Holds.field holds2 (Holds.field holds3 trivial)))), valid_free _ (by decide) _⟩, fun _ => by rw [there]; exact writable⟩
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; exact ⟨⟨whole.low, whole.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, whole.bytes j hj⟩⟩

def held : header.Held := ⟨(fields, ()), (), (), (), (), (), ()⟩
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
  refine ⟨base, OpenDoor.clear2.accessPlan base, machine, first, Own.none, (), held, ⟨by decide, by decide⟩, loaded, safe, det checked, entered, by decide, by decide +kernel, ⟨[], _, fun _ => rfl, rfl, trivial⟩,
    nofun, nofun, nofun, trivial, nofun, nofun, ⟨nofun, nofun, trivial, trivial, inputs _, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, by decide +kernel, fun h => absurd rfl h, rfl, apart _ _ _,
    fun _ => ?_, nofun, apart _ _ _, nofun, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; decide⟩
  · unfold Header.Small; decide +kernel
  · intro a ha
    cases List.mem_singleton.mp ha
    show 0 < 24; decide
  · intro a ha
    cases List.mem_singleton.mp ha
    show 2^32 ≤ (arg 64 first 0).toNat
    rw [x0]; decide
  · show 24 + 0 < 2^32; decide
  · simp [Long, held]
/-- first and size are as before, have and next are 0. -/
theorem answer : value (header.seen first) held = .returns ⟨(), (), ⟨((#v[7#64], #v[8#32], #v[0#32], #v[0#32], ()), ()), (), (), (), (), ()⟩, []⟩ := rfl
/-- The address of the store is no multiple of 8, and its eight bytes lie on two pages. -/
theorem places : 0x100000ffc % 8 ≠ 0 ∧ 0x100000ffc / 4096 ≠ (0x100000ffc + 7) / 4096 := by decide
end OpenDoor.clear2.Example

namespace OpenDoor.clear2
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
end OpenDoor.clear2
end
