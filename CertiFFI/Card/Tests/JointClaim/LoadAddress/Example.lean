/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LoadAddress.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! The example call stands at load address 0. x1 is the address of `twice`. -/
noncomputable section
namespace CertiFFI.Card.Tests.LoadAddress.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev base : BitVec 64 := 0x0#64
abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def twiceWords : List (BitVec 32) := (List.range CertiFFI.Card.Tests.LoadAddress.twice.listing.count).map CertiFFI.Card.Tests.LoadAddress.twice.listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x10000010 ≤ i ∧ i < 0x10000028 then wordByte words_ (i - 0x10000010) else if 0x10000000 ≤ i ∧ i < 0x10000008 then wordByte twiceWords (i - 0x10000000) else 0#8
def sites : List Nat := (List.range 6).map (0x10000010 + 4 * ·) ++ [0x10000000, 0x10000004]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 8176 16
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 8176 ∨ 8176 + 16 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 20).setIfInBounds 1 0x10000000).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10000010#64
theorem sp : start.regs.SP_EL0 = 0x2000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem twice_code : ∀ i < CertiFFI.Card.Tests.LoadAddress.twice.listing.count, machine.code (Layout.pc CertiFFI.Card.Tests.LoadAddress.twice.code.pc CertiFFI.Card.Tests.LoadAddress.twice.listing i) (CertiFFI.Card.Tests.LoadAddress.twice.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc CertiFFI.Card.Tests.LoadAddress.twice.code.pc CertiFFI.Card.Tests.LoadAddress.twice.listing) (words := CertiFFI.Card.Tests.LoadAddress.twice.listing.words) (count := CertiFFI.Card.Tests.LoadAddress.twice.listing.count) (ret := home) (by decide +kernel)
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 6 then code.pc else CertiFFI.Card.Tests.LoadAddress.twice.code.pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 6 then code.width else CertiFFI.Card.Tests.LoadAddress.twice.code.width
def plan : AccessPlan := Layout.plan place widths [listing, CertiFFI.Card.Tests.LoadAddress.twice.listing]
theorem fits : Layout.fits place [listing, CertiFFI.Card.Tests.LoadAddress.twice.listing] = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code base :: header.reaches base) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := [listing, CertiFFI.Card.Tests.LoadAddress.twice.listing]) (t := listing) fits (List.Mem.head _) fn_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := [listing, CertiFFI.Card.Tests.LoadAddress.twice.listing]) (t := CertiFFI.Card.Tests.LoadAddress.twice.listing) fits (List.Mem.tail _ (List.Mem.head _)) twice_code (by decide +kernel)⟩
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x10000010) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000010 by decide +kernel) ▸ h
theorem aimed : arg 64 start 1 = 0x10000000#64 := by rw [arg_64 start 1 (by decide)]; decide +kernel
/-- The condition of the caller: x1 is the address of `twice`. -/
theorem points_there : arg 64 start 1 = base + BitVec.ofNat 64 0x10000000 := aimed.trans (by decide)
theorem open_page : UserView.el0FetchGuarded? (seeReset start) (base + BitVec.ofNat 64 0x10000000) = some false := by
  have h := (Platform.Linked.Mapping.byteOfRange (show mapping.rangeOK 0x10000000 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) 0x10000010#64
  have same : (base + BitVec.ofNat 64 0x10000000 : BitVec 64) = BitVec.ofNat 64 (0x10000000 + 0) := by decide
  rw [Platform.Linked.Mapping.reset (d := args)]
  exact (congrArg (UserView.el0FetchGuarded? _) same).trans h
theorem stack : StackGiven 16 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000010#64 writable 8176 16 (by decide) (by decide) (by decide +kernel) rfl
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩
theorem example_ : Example header .fixed true none none () (fun _ _ => True) (fun _ _ => 16) 16 (exactly value) := by
  have single : ∀ x : Area, ApartAll [] [x] := by
    intro x i j hi hj lt
    have hj1 : j < 1 := hj
    omega
  refine ⟨base, plan, machine, start, own, (), held, ⟨by decide, by decide⟩, loaded, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun, ?_, trivial, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, nofun, nofun, nofun, ?_, ?_, by unfold Header.Distinct; decide⟩
  · exact ⟨nofun, fun p m => by cases List.mem_singleton.mp m; exact points_there, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · exact single _
  · exact single _
  · exact fun _ => ⟨nofun, ⟨nofun, show 0 < 2 ^ 32 by decide, trivial⟩, trivial, trivial, nofun⟩
  · intro d m
    cases List.mem_singleton.mp m
    exact open_page
end CertiFFI.Card.Tests.LoadAddress.Example

namespace CertiFFI.Card.Tests.LoadAddress
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) where
  sound := rfl
  settled := nofun
  fair _ := trivial
  outside := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned := by show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true; decide +kernel
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers k a h p := by cases h
  works _ := works
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.LoadAddress
end
