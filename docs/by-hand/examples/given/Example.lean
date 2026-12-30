/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.given.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `given` in which all premises hold together: the file loaded at 0x80000000, x0 = 20, x1 = the address of `twice`, the stack below 0x2000. The answer is 41. And the whole certificate. -/
noncomputable section
namespace OpenDoor.given.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open OpenDoor.given.Steps.given
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Linux has moved the file by this much. -/
abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def twiceWords : List (BitVec 32) := (List.range OpenDoor.twice.listing.count).map OpenDoor.twice.listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x80000870 ≤ i ∧ i < 0x80000888 then wordByte words_ (i - 0x80000870) else if 0x80000860 ≤ i ∧ i < 0x80000868 then wordByte twiceWords (i - 0x80000860) else 0#8
def sites : List Nat := (List.range 6).map (0x80000870 + 4 * ·) ++ [0x80000860, 0x80000864]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 8176 16
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 8176 ∨ 8176 + 16 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 20).setIfInBounds 1 0x80000860).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x80000870#64
theorem sp : start.regs.SP_EL0 = 0x2000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc (code base).pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem twice_code : ∀ i < OpenDoor.twice.listing.count, machine.code (Layout.pc (OpenDoor.twice.code base).pc OpenDoor.twice.listing i) (OpenDoor.twice.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (OpenDoor.twice.code base).pc OpenDoor.twice.listing) (words := OpenDoor.twice.listing.words) (count := OpenDoor.twice.listing.count) (ret := home) (by decide +kernel)
/-- Two codes: which one a text is, is read off its number of instructions. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 6 then (code base).pc else (OpenDoor.twice.code base).pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 6 then (code base).width else (OpenDoor.twice.code base).width
def plan : AccessPlan := Layout.plan place widths [listing, OpenDoor.twice.listing]
theorem fits : Layout.fits place [listing, OpenDoor.twice.listing] = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code base :: header.reaches base) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := [listing, OpenDoor.twice.listing]) (t := listing) fits (List.Mem.head _) fn_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := [listing, OpenDoor.twice.listing]) (t := OpenDoor.twice.listing) fits (List.Mem.tail _ (List.Mem.head _)) twice_code (by decide +kernel)⟩
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x80000870) rfl checked (by decide +kernel)
  exact (show Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000870 by decide +kernel) ▸ h
/-- The page of `twice` is not guarded: the new premise holds in this call. -/
theorem open_page : UserView.el0FetchGuarded? (seeReset start) (base + BitVec.ofNat 64 0x860) = some false := by
  have h := (Platform.Linked.Mapping.byteOfRange (show mapping.rangeOK 0x80000860 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) 0x80000870#64
  have same : (base + BitVec.ofNat 64 0x860 : BitVec 64) = BitVec.ofNat 64 (0x80000860 + 0) := by decide
  rw [Platform.Linked.Mapping.reset (d := args)]
  exact (congrArg (UserView.el0FetchGuarded? _) same).trans h
theorem stack : StackGiven 16 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000870#64 writable 8176 16 (by decide) (by decide) (by decide +kernel) rfl

/-- No function is assumed, so nobody asks for the library's memory. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩
theorem example_ : Example header .anywhere true none none () (header.HoldsMoved .anywhere none (fun _ _ => True) (fun _ _ => 16) (exactly value) fun _ _ => []) (fun _ _ => 16) 16 (exactly value) := by
  have single : ∀ x : Area, ApartAll [] [x] := by
    intro x i j hi hj lt
    have hj1 : j < 1 := hj
    omega
  refine ⟨base, plan, machine, start, own, (), held, ⟨by decide, by decide⟩, loaded, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun, ?_, .intro trivial fun _ _ _ _ _ => ⟨trivial, rfl, rfl, [], _, fun _ => rfl, rfl, trivial⟩, by rw [sp]; decide, fun _ => stack, rfl, ?_, fun _ => ⟨by decide +kernel, by decide +kernel⟩, nofun, ?_, nofun, nofun, nofun, ?_, ?_, by unfold Header.Distinct; decide⟩
  · exact ⟨nofun, fun p m => by cases List.mem_singleton.mp m; rfl, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · exact single _
  · exact single _
  · exact fun _ => ⟨nofun, ⟨nofun, show 0 < 2 ^ 32 by decide, trivial⟩, trivial, trivial, nofun⟩
  · intro d m
    cases List.mem_singleton.mp m
    exact open_page

end OpenDoor.given.Example

namespace OpenDoor.given
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- The certificate for the whole function. No function is assumed. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) where
  sound := rfl
  settled := nofun
  fair _ := trivial
  outside _ _ _ := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned base _ _ := by
    show (alignedFor header.arrays (header.code base) && (header.reaches base).all Code.aligned) = true
    exact (by decide +kernel : (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true)
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers k a h p := by cases h
  works _ base _ _ := works base
/-- The joint claim holds an example call itself: `returns`. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) := result
end OpenDoor.given
end
