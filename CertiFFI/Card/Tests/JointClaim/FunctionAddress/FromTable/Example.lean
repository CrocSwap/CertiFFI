/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.FunctionAddress.FromTable.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
noncomputable section
namespace CertiFFI.Card.Tests.FunctionAddress.FromTable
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
abbrev table := entry base
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x80010050 ≤ i ∧ i < 0x8001005c then (words_[(i - 0x80010050) / 4]?.getD 0).extractLsb' (8 * ((i - 0x80010050) % 4)) 8 else
  if 0x8002fec8 ≤ i then table.bytes[i - 0x8002fec8]?.getD 0 else 0
def sites : List Nat := (List.range 3).map (0x80010050 + 4 * ·)
def mapping : Platform.Linked.Mapping := Platform.Linked.mapping sites 0x8002fec8
abbrev machine : Env := Platform.Linked.imageEnv page sites home
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
#print axioms checked

theorem safe : machine.Safe := Platform.Linked.safe checked
#print axioms safe

theorem det : CodeDet machine.code := Platform.Linked.det checked
#print axioms det

abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args mapping 0x80010050#64
theorem loaded : Claim.Loaded (CertiFFI.Card.Tests.FunctionAddress.FromTable.accessPlan base) machine [CertiFFI.Card.Tests.FunctionAddress.FromTable.code base] :=
  CertiFFI.Card.Tests.FunctionAddress.FromTable.loaded (by decide) (by decide) (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (CertiFFI.Card.Tests.FunctionAddress.FromTable.code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
#print axioms loaded

theorem entered : At machine (Layout.pc (CertiFFI.Card.Tests.FunctionAddress.FromTable.code base).pc (CertiFFI.Card.Tests.FunctionAddress.FromTable.code base).text 0) first := by
  have entry : Layout.pc (CertiFFI.Card.Tests.FunctionAddress.FromTable.code base).pc (CertiFFI.Card.Tests.FunctionAddress.FromTable.code base).text 0 = BitVec.ofNat 64 0x80010050 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 0x80010050) rfl checked (by decide +kernel)
#print axioms entered

theorem file : FileData first base [table] := by
  refine Platform.Linked.fileDataPages_at (d := args) mapping 0x80010050#64 base [table] rfl (by decide +kernel) (by decide) (by decide +kernel) ?_
  intro c hc j hj
  cases List.mem_singleton.mp hc
  have h : j < 8 := hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel +revert
#print axioms file

def held : header.Held := ⟨(), (), (), (), (), (), ()⟩
theorem apart : ApartAll [] [⟨true, below first 0, 0⟩, ⟨false, table.start base, 8⟩] := by
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact .inr (.inl fun n _ => Nat.zero_le _)
#print axioms apart

theorem inputs (g : Vector (BitVec 64) 31) : ∀ w ∈ header.inputs, w.ok g := by
  intro w hw
  have ok : ∀ w ∈ header.inputs, w.valid = [] := by decide
  exact .inl (ok w hw)
#print axioms inputs

theorem call : Joint.Example header .anywhere true none none () allowed (fun _ _ => 0) 0 value :=
  ⟨base, CertiFFI.Card.Tests.FunctionAddress.FromTable.accessPlan base, machine, first, Own.none, (), held, ⟨by decide, by decide⟩, loaded, safe, det, entered, by decide, by decide +kernel, ⟨[], _, fun _ => rfl, ⟨base, by decide, by decide, rfl⟩, trivial⟩,
    nofun, nofun, nofun, trivial, nofun, nofun, ⟨file, nofun, trivial, trivial, inputs _, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, by decide +kernel, fun h => absurd rfl h, rfl, apart,
    fun _ => by unfold Header.Small; decide +kernel, nofun, apart, nofun, nofun, nofun, fun _ => ⟨nofun, ⟨nofun, by decide, by simp [Long]⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; decide⟩
#print axioms call

end Example

/-- THE STATEMENT, for every load address, and its certificate. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => value) where
  sound := by decide +kernel
  settled := nofun
  fair _ := trivial
  outside := fun base _ low =>
    have apart : OutsideCode base [entry base] [CertiFFI.Card.Tests.FunctionAddress.FromTable.code base] :=
      outsideCode_moved (address := 0x10050)
        (by simp [constantsSound, Constant.agree, show (entry base).fine = true by rfl])
        low rfl (by decide +kernel : Layout.movable 0x10050 listing = true)
        (by rfl : outsideInFile [entry base] [(0x10050, 3)] = true)
    ⟨⟨apart, nofun⟩, nofun, nofun⟩
  aligned := by
    intro base _ _
    show (alignedFor header.arrays (CertiFFI.Card.Tests.FunctionAddress.FromTable.code base) && true) = true
    rw [Bool.and_true]
    exact (by decide +kernel : ((List.range listing.count).all fun i => CertiFFI.Card.Tests.FunctionAddress.FromTable.width i == Claim.align (listing.op i)) = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.call⟩
  leaves i := i.elim0
  pointers _ _ h := nomatch h
  works := works
#print axioms result

/-- One ordinary call meets every condition. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => value) := result
#print axioms Example.runs

end CertiFFI.Card.Tests.FunctionAddress.FromTable
end
