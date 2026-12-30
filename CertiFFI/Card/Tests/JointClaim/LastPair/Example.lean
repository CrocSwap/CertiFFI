/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LastPair.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! The example loads both functions at base 0x80000000.
The six bytes start at an odd address. The final halfword is 0x0403. -/
noncomputable section
namespace CertiFFI.Card.Tests.LastPair.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def sizeWords : List (BitVec 32) := (List.range Size.listing.count).map Size.listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x80000770 ≤ i ∧ i < 0x800007a4 then wordByte words_ (i - 0x80000770) else
  if 0x80000760 ≤ i ∧ i < 0x80000768 then wordByte sizeWords (i - 0x80000760) else
  if 0x100000001 ≤ i then small[i - 0x100000001]?.getD 0 else 0#8
def sites : List Nat := (List.range 13).map (0x80000770 + 4 * ·) ++ [0x80000760, 0x80000764]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 8176 16
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 8176 ∨ 8176 + 16 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100000001).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x80000770#64
theorem sp : start.regs.SP_EL0 = 0x2000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc (code base).pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem size_code : ∀ i < Size.listing.count, machine.code (Layout.pc (Size.code base).pc Size.listing i) (Size.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (Size.code base).pc Size.listing) (words := Size.listing.words) (count := Size.listing.count) (ret := home) (by decide +kernel)
/-- The two listings have different instruction counts. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 13 then (code base).pc else (Size.code base).pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 13 then (code base).width else (Size.code base).width
def plan : AccessPlan := Layout.plan place widths [listing, Size.listing]
theorem fitsPlan : Layout.fits place [listing, Size.listing] = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code base :: header.reaches base) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := [listing, Size.listing]) (t := listing) fitsPlan (List.Mem.head _) fn_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := [listing, Size.listing]) (t := Size.listing) fitsPlan (List.Mem.tail _ (List.Mem.head _)) size_code (by decide +kernel)⟩
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x80000770) rfl checked (by decide +kernel)
  exact (show Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000770 by decide +kernel) ▸ h
theorem stack : StackGiven 16 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000770#64 writable 8176 16 (by decide) (by decide) (by decide +kernel) rfl

/-- No function is assumed, so nobody asks for the library's memory. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (), (), (), (small, ()), (), ()⟩

theorem address : record.place.address start = 0x100000001#64 := by
  rw [← pointer]
  decide +kernel

theorem example_value : last held.coded.1 = 0x0403#64 := small_last.2

theorem atByte (i : Nat) (hi : i < 6) :
    ReadOK start (memory start) (0x100000001#64 + BitVec.ofNat 64 i) 1 (small[i]'hi) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Platform.Linked.readElement (d := args) mapping 0x80000770#64 0x100000001 1 6 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x80000770#64 0x100000002 1 0 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x80000770#64 0x100000003 1 1 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x80000770#64 0x100000004 1 2 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x80000770#64 0x100000005 1 3 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x80000770#64 0x100000006 1 4 rfl (by decide +kernel) (by decide +kernel)

theorem given : CodedGiven record start small := by
  have bytes (i : Nat) (hi : i < small.length) :
      memory start (record.place.address start + BitVec.ofNat 64 i) = some small[i] := by
    rw [address]
    have b := (atByte i hi).bytes 0 (by decide)
    rw [BitVec.add_zero] at b
    exact b.trans (congrArg some (BitVec.eq_of_toNat_eq (by simp)))
  have low : (record.place.address start).toNat + small.length ≤ 2^55 := by rw [address]; decide
  refine ⟨by rw [address]; decide, small_last.1, low, ⟨⟨low, ?_⟩, ?_⟩, bytes⟩
  · intro i hi
    rw [address]
    have h := (atByte i hi).normal 0 (by decide)
    rwa [BitVec.add_zero] at h
  · intro i hi
    show (memory start _).isSome
    rw [bytes i hi]
    rfl

theorem apart (w : Bool) : ApartAll [] [⟨true, below start 16, 16⟩,
    ⟨w, record.place.address start, small.length⟩] := by
  rw [address]
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine .inr (.inl ?_)
  show Versions.Apart 8176#64 16 0x100000001#64 6
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem example_ : Example header .anywhere true none none () (fun _ _ => True)
    (fun _ _ => 16) 16 (exactly value) := by
  refine ⟨base, plan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded, safe,
    Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun,
    ?_, trivial, by rw [sp]; decide, fun _ => stack, rfl, apart false, ?_, nofun,
    apart true, nofun, nofun, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, ⟨given, trivial⟩,
      trivial, trivial, trivial, trivial⟩
  · intro _
    unfold Header.Small
    decide +kernel
  · intro _
    refine ⟨?_, ⟨nofun, show 0 < 2 ^ 32 by decide, trivial⟩, trivial, trivial, nofun⟩
    intro a h
    cases List.mem_singleton.mp h
    exact show 0 < small.length by decide

end CertiFFI.Card.Tests.LastPair.Example

namespace CertiFFI.Card.Tests.LastPair
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
set_option maxRecDepth 20000

theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) where
  sound := sound
  settled := by
    intro c h
    cases List.mem_singleton.mp h
    exact settled
  fair _ := trivial
  outside := fun _ _ _ => ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned := aligned8
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers k a h p := by cases h
  works _ := fun base _ _ => works base

theorem fits : Statement := result
/-- One ordinary call meets every condition: the record 6, 0, 1, 2, 3, 4 at the odd address 0x100000001. -/
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .anywhere true none none () (fun _ _ => True) (fun _ _ => 16) 16 (exactly value) := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.LastPair
end

#print axioms CertiFFI.Card.Tests.LastPair.Example.example_
#print axioms CertiFFI.Card.Tests.LastPair.result
#print axioms CertiFFI.Card.Tests.LastPair.fits
