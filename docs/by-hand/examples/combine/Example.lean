/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.combine.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `combine` that meets every premise, in a file that lies at 0x80000000: combine(3, 10, 3). The byte 8 of the table leads to the fourth case. Then the whole certificate. -/
noncomputable section
namespace OpenDoor.combine
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace Example
abbrev home : BitVec 64 := 0x5000#64
abbrev base : BitVec 64 := 0x80000000#64
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
/-- The code and the table, each at its place in the file. All other bytes are 0. -/
def page (i : Nat) : BitVec 8 :=
  if 0x80000500 ≤ i ∧ i < 0x80000558 then (words_[(i - 0x80000500) / 4]?.getD 0).extractLsb' (8 * ((i - 0x80000500) % 4)) 8 else
  if 0x8000056c ≤ i then table.bytes[i - 0x8000056c]?.getD 0 else 0
def sites : List Nat := (List.range 22).map (0x80000500 + 4 * ·)
def mapping : Platform.Linked.Mapping := Platform.Linked.mapping sites 0x8000056c
abbrev machine : Env := Platform.Linked.imageEnv page sites home
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem safe : machine.Safe := Platform.Linked.safe checked
theorem det : CodeDet machine.code := Platform.Linked.det checked
abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 3).setIfInBounds 1 10).setIfInBounds 2 3).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args mapping 0x80000500#64
theorem loaded : Claim.Loaded (OpenDoor.combine.accessPlan base) machine [OpenDoor.combine.code base] :=
  OpenDoor.combine.loaded (by decide) (by decide) (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (OpenDoor.combine.code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (OpenDoor.combine.code base).pc (OpenDoor.combine.code base).text 0) first := by
  have entry : Layout.pc (OpenDoor.combine.code base).pc (OpenDoor.combine.code base).text 0 = BitVec.ofNat 64 0x80000500 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 0x80000500) rfl checked (by decide +kernel)
theorem file : FileData first base [table] := by
  refine Platform.Linked.fileDataPages_at (d := args) mapping 0x80000500#64 base [table] rfl (by decide +kernel) (by decide) (by decide +kernel) ?_
  intro c hc j hj
  cases List.mem_singleton.mp hc
  have h : j < 6 := hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel +revert
theorem landing : header.landing base first := by
  intro d hd
  have ok : header.lands.all (fun i => mapping.rangeOK (0x80000000 + i) 4) = true := by decide +kernel
  have h := (Platform.Linked.Mapping.byteOfRange (List.all_eq_true.mp ok d hd) 0 (by decide)).unguarded (d := args) 0x80000500#64
  have e : base + BitVec.ofNat 64 d = BitVec.ofNat 64 (0x80000000 + d) := (BitVec.ofNat_add ..).symm
  rw [Platform.Linked.Mapping.reset (d := args), e]
  simpa using h
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩
theorem apart : ApartAll [] [⟨true, below first 0, 0⟩, ⟨false, table.start base, 6⟩] := by
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact .inr (.inl fun n _ => Nat.zero_le _)
theorem inputs (g : Vector (BitVec 64) 31) : ∀ w ∈ header.inputs, w.ok g := by
  intro w hw
  have ok : ∀ w ∈ header.inputs, w.valid = [] := by decide
  exact .inl (ok w hw)
theorem call : Joint.Example header .anywhere true none none () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) :=
  ⟨base, OpenDoor.combine.accessPlan base, machine, first, Own.none, (), held, ⟨by decide, by decide⟩, loaded, safe, det, entered, by decide, by decide +kernel, ⟨[], _, fun _ => rfl, rfl, trivial⟩,
    nofun, nofun, nofun, trivial, nofun, nofun, ⟨file, nofun, trivial, trivial, inputs _, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, by decide +kernel, fun h => absurd rfl h, rfl, apart,
    fun _ => by unfold Header.Small; decide +kernel, nofun, apart, nofun, nofun, nofun, fun _ => ⟨nofun, ⟨nofun, by decide, by simp [Long]⟩, trivial, trivial, nofun⟩, landing, by unfold Header.Distinct; decide⟩
/-- The example takes the fourth case: the byte is 8, the jump goes to the instruction 18, the answer is 10 or 3 = 11. -/
theorem fourth : index first = 3 ∧ entryByte 3 = 8 ∧ slot 3 = 18 ∧ combine (index first) first.regs.gpr[1] first.regs.gpr[2] = 11 := by decide +kernel
end Example

/-- THE STATEMENT, for every load address, and its certificate. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => exactly value) where
  sound := by decide +kernel
  settled := nofun
  fair _ := trivial
  outside := fun base _ low =>
    have apart : OutsideCode base [table] [OpenDoor.combine.code base] :=
      outsideCode_moved (address := 0x500) (by decide +kernel) low rfl (by decide +kernel : Layout.movable 0x500 listing = true) (by decide +kernel : outsideInFile [table] [(0x500, 22)] = true)
    ⟨⟨apart, nofun⟩, nofun, nofun⟩
  aligned := by
    intro base _ _
    show (alignedFor header.arrays (OpenDoor.combine.code base) && true) = true
    rw [Bool.and_true]
    exact (by decide +kernel : ((List.range listing.count).all fun i => OpenDoor.combine.width i == Claim.align (listing.op i)) = true)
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
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => exactly value) := result
end OpenDoor.combine
end
