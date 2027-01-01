/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.CallVisible.LastProof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
/-! One call of `last` in which all premises hold together: the file loaded at 0x80000000, x0 = 20, the address of `twice` at 0x8001ffc0, where the loader writes it, no stack space. The answer is 42. -/
noncomputable section
namespace CertiFFI.Card.Tests.CallVisible.Last.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Tests.CallVisible.Last.Steps.last
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Linux has moved the file by this much. -/
abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def twiceWords : List (BitVec 32) := (List.range CertiFFI.Card.Tests.CallVisible.Twice.listing.count).map CertiFFI.Card.Tests.CallVisible.Twice.listing.words
def stubWords : List (BitVec 32) := (List.range CertiFFI.Card.Tests.CallVisible.TwiceStub.listing.count).map CertiFFI.Card.Tests.CallVisible.TwiceStub.listing.words
/-- What the loader has written for `twice`. -/
def entry (b : BitVec 64) : Constant := ⟨0x1ffc0, bytes8 (b + 0x630#64)⟩
def page (i : Nat) : BitVec 8 :=
  if 0x80000660 ≤ i ∧ i < 0x80000668 then wordByte words_ (i - 0x80000660) else if 0x80000630 ≤ i ∧ i < 0x80000638 then wordByte twiceWords (i - 0x80000630) else
  if 0x80000510 ≤ i ∧ i < 0x80000520 then wordByte stubWords (i - 0x80000510) else if 0x8001ffc0 ≤ i then (entry base).bytes[i - 0x8001ffc0]?.getD 0 else 0#8
def sites : List Nat := (List.range 2).map (0x80000660 + 4 * ·) ++ [0x80000630, 0x80000634] ++ (List.range 4).map (0x80000510 + 4 * ·)
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x8001ffc0 []
abbrev machine := Platform.Linked.imageEnv page sites home
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem safe : machine.Safe := Platform.Linked.safe checked
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 20).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x80000660#64
theorem sp : start.regs.SP_EL0 = 0x2000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc (code base).pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem twice_code : ∀ i < CertiFFI.Card.Tests.CallVisible.Twice.listing.count, machine.code (Layout.pc (CertiFFI.Card.Tests.CallVisible.Twice.code base).pc CertiFFI.Card.Tests.CallVisible.Twice.listing i) (CertiFFI.Card.Tests.CallVisible.Twice.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (CertiFFI.Card.Tests.CallVisible.Twice.code base).pc CertiFFI.Card.Tests.CallVisible.Twice.listing) (words := CertiFFI.Card.Tests.CallVisible.Twice.listing.words) (count := CertiFFI.Card.Tests.CallVisible.Twice.listing.count) (ret := home) (by decide +kernel)
theorem stub_code : ∀ i < CertiFFI.Card.Tests.CallVisible.TwiceStub.listing.count, machine.code (Layout.pc (CertiFFI.Card.Tests.CallVisible.TwiceStub.code base).pc CertiFFI.Card.Tests.CallVisible.TwiceStub.listing i) (CertiFFI.Card.Tests.CallVisible.TwiceStub.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (CertiFFI.Card.Tests.CallVisible.TwiceStub.code base).pc CertiFFI.Card.Tests.CallVisible.TwiceStub.listing) (words := CertiFFI.Card.Tests.CallVisible.TwiceStub.listing.words) (count := CertiFFI.Card.Tests.CallVisible.TwiceStub.listing.count) (ret := home) (by decide +kernel)
/-- Both functions have two instructions. The first word distinguishes them. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.words 0 = 0x91000400#32 then (code base).pc else if t.count = 4 then (CertiFFI.Card.Tests.CallVisible.TwiceStub.code base).pc else (CertiFFI.Card.Tests.CallVisible.Twice.code base).pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.words 0 = 0x91000400#32 then (code base).width else if t.count = 4 then (CertiFFI.Card.Tests.CallVisible.TwiceStub.code base).width else (CertiFFI.Card.Tests.CallVisible.Twice.code base).width
abbrev texts : List Listing.Text := [listing, CertiFFI.Card.Tests.CallVisible.TwiceStub.listing, CertiFFI.Card.Tests.CallVisible.Twice.listing]
def plan : AccessPlan := Layout.plan place widths texts
theorem fits : Layout.fits place texts = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code base :: header.reaches base) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := texts) (t := listing) fits (List.Mem.head _) fn_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := texts) (t := CertiFFI.Card.Tests.CallVisible.TwiceStub.listing) fits (List.Mem.tail _ (List.Mem.head _)) stub_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := texts) (t := CertiFFI.Card.Tests.CallVisible.Twice.listing) fits (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) twice_code (by decide +kernel)⟩
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x80000660) rfl checked (by decide +kernel)
  exact (show Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000660 by decide +kernel) ▸ h
/-- The indirect branch lands on an unguarded page. -/
theorem open_page : UserView.el0FetchGuarded? (seeReset start) (base + BitVec.ofNat 64 0x630) = some false := by
  have h := (Platform.Linked.Mapping.byteOfRange (show mapping.rangeOK 0x80000630 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) 0x80000660#64
  have same : (base + BitVec.ofNat 64 0x630 : BitVec 64) = BitVec.ofNat 64 (0x80000630 + 0) := by decide
  rw [Platform.Linked.Mapping.reset (d := args)]
  exact (congrArg (UserView.el0FetchGuarded? _) same).trans h
theorem file : FileData start base (header.tables base) := by
  refine Platform.Linked.fileDataPages_at (d := args) mapping 0x80000660#64 base [entry base] rfl (by decide +kernel) (by decide) (by decide +kernel) ?_
  intro c hc j hj
  cases List.mem_singleton.mp hc
  have h : j < 8 := hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel +revert
theorem apart : ApartAll [] [⟨true, below start 0, 0⟩, ⟨false, (entry base).start base, 8⟩] := by
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact .inr (.inl (show Versions.Apart 0x2000#64 0 0x8001ffc0#64 8 from by intro x hx; bv_omega))

/-- No function is assumed, so nobody asks for the library's memory. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩
theorem answer : value (header.seen start) held = .returns ⟨42#64, (), ⟨(), (), (), (), (), ()⟩, []⟩ := rfl
theorem example_ : Example header .anywhere true none none () (header.HoldsMoved .anywhere none (fun _ _ => True) (fun _ _ => 0) (exactly value) fun _ _ => []) (fun _ _ => 0) 0 (exactly value) := by
  refine ⟨base, plan, machine, start, own, (), held, ⟨by decide, by decide⟩, loaded, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun, ?_, .intro trivial fun _ _ _ _ _ => ⟨trivial, rfl, rfl, [], _, fun _ => rfl, rfl, trivial⟩, by rw [sp]; decide, fun h => absurd h (by decide), rfl, ?_, fun _ => ⟨by decide +kernel, by decide +kernel⟩, nofun, ?_, nofun, nofun, nofun, ?_, ?_, by unfold Header.Distinct; decide⟩
  · exact ⟨file, nofun, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · exact apart
  · exact apart
  · exact fun _ => ⟨nofun, ⟨nofun, show 0 < 2 ^ 32 by decide, trivial⟩, trivial, trivial, nofun⟩
  · intro d m
    cases List.mem_singleton.mp m
    exact open_page

end CertiFFI.Card.Tests.CallVisible.Last.Example

namespace CertiFFI.Card.Tests.CallVisible.Last
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- The certificate for the whole function. No function is assumed. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => exactly value) where
  sound := rfl
  settled := nofun
  fair _ := trivial
  outside base _ low := by
    have sound : constantsSound [Example.entry base] = true := by simp [constantsSound, Constant.agree, show (Example.entry base).fine = true by rfl]
    have one : OutsideCode base [Example.entry base] [code base] := outsideCode_moved (address := 0x660) sound low rfl (by decide +kernel : Layout.movable 0x660 listing = true) (by rfl : outsideInFile [Example.entry base] [(0x660, 2)] = true)
    have two : OutsideCode base [Example.entry base] [CertiFFI.Card.Tests.CallVisible.TwiceStub.code base] := outsideCode_moved (address := 0x510) sound low rfl (by decide +kernel : Layout.movable 0x510 CertiFFI.Card.Tests.CallVisible.TwiceStub.listing = true) (by rfl : outsideInFile [Example.entry base] [(0x510, 4)] = true)
    have three : OutsideCode base [Example.entry base] [CertiFFI.Card.Tests.CallVisible.Twice.code base] := outsideCode_moved (address := 0x630) sound low rfl (by decide +kernel : Layout.movable 0x630 CertiFFI.Card.Tests.CallVisible.Twice.listing = true) (by rfl : outsideInFile [Example.entry base] [(0x630, 2)] = true)
    refine ⟨⟨fun c hc f hf => ?_, nofun⟩, nofun, nofun⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact one c hc _ (List.mem_singleton_self _)
    rcases List.mem_cons.mp hf with rfl | hf
    · exact two c hc _ (List.mem_singleton_self _)
    cases List.mem_singleton.mp hf
    exact three c hc _ (List.mem_singleton_self _)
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
  works _ base page low := works base page low
/-- The joint claim holds an example call itself: `returns`. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.CallVisible.Last
end
