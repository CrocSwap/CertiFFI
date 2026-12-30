/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.choose.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformVars
import CertiFFI.Card.Entry.CallSafety.PlatformStruct
/-! One call of `choose` in which all premises hold together: x0 = 21, the stack below 0x2000, `last` holds 0. And the whole certificate. -/
noncomputable section
namespace OpenDoor.choose.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open OpenDoor.note (last)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def chooseWords : List (BitVec 32) := (List.range listing.count).map listing.words
def noteWords : List (BitVec 32) := (List.range note.listing.count).map note.listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x10000850 ≤ i ∧ i < 0x10000874 then wordByte chooseWords (i - 0x10000850) else if 0x10000830 ≤ i ∧ i < 0x10000850 then wordByte noteWords (i - 0x10000830) else 0#8
def sites : List Nat := (List.range 17).map (0x10000830 + 4 * ·)
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1, 0x10091]
/-- What a run may write: 32 bytes of stack, and `last`. -/
abbrev windows : List (Nat × Nat) := [(8160, 32), (0x10091988, 8)]
abbrev machine := Platform.Linked.multiOutputEnv page sites home windows
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem stackPage : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem lastPage : mapping.outputOK 0x10091988 8 = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.multiOutputSafe checked (by decide)
  have ok : (windows.all fun w => sites.all fun i => decide (i + 4 ≤ w.1 ∨ w.1 + w.2 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 21).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10000850#64
theorem sp : start.regs.SP_EL0 = 0x2000#64 := rfl
theorem pick_code : ∀ i < listing.count, machine.code (Layout.pc code.pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem note_code : ∀ i < note.listing.count, machine.code (Layout.pc note.code.pc note.listing i) (note.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc note.code.pc note.listing) (words := note.listing.words) (count := note.listing.count) (ret := home) (by decide +kernel)
/-- Two codes: which one a text is, is read off its number of instructions. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 9 then code.pc else note.code.pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 9 then code.width else note.code.width
def plan : AccessPlan := Layout.plan place widths [listing, note.listing]
theorem fits : Layout.fits place [listing, note.listing] = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code 0 :: header.reaches 0) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := [listing, note.listing]) (t := listing) fits (List.Mem.head _) pick_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := [listing, note.listing]) (t := note.listing) fits (List.Mem.tail _ (List.Mem.head _)) note_code (by decide +kernel)⟩
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x10000850) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000850 by decide +kernel) ▸ h
theorem stack : StackGiven 32 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  have inPage : mapping.outputOK 8160 32 = true := by decide +kernel
  exact Platform.Linked.multiByteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000850#64 (List.mem_cons_self ..) inPage (base := 8160) (depth := 32) (by decide) (by decide) (by decide +kernel) rfl
/-- The same field in the words of the platform's lemmas (without the list of permitted values, which is empty here). -/
abbrev field : List Claim.Part := [⟨0, 8, 1⟩]
def before : Memory.Contents last.parts := Platform.Linked.structContents page 0x10091988 field
theorem lastRange : mapping.rangeOK 0x10091988 8 = true := by decide +kernel
theorem lastGiven : VariableGiven 0 last machine start before := by
  have at_ : last.start 0 = BitVec.ofNat 64 0x10091988 := by decide
  have read := Platform.Linked.structRead (d := args) mapping 0x10000850#64 0x10091988 8 rfl lastRange
  refine ⟨by decide, by decide, ⟨at_ ▸ read, ?_⟩, fun _ => ?_⟩
  · rw [at_]; exact Platform.Linked.structHolds (d := args) mapping 0x10000850#64 0x10091988 8 rfl lastRange field (by decide)
  · rw [at_]
    refine ⟨read.1, fun j hj => ?_, fun q hq => ?_⟩
    · have hj : j < 8 := hj
      rw [← BitVec.ofNat_add]
      exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000850#64 lastPage (0x10091988 + j) 1 (by omega) (by omega)).access
    · obtain ⟨y, hy, tag⟩ := (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000850#64 lastPage 0x10091988 8 (by omega) (by omega)).inW q hq
      exact ⟨y, ⟨(0x10091988, 8), List.mem_cons_of_mem _ (List.mem_cons_self ..), hy⟩, tag⟩

/-- No function is assumed, so nobody asks for the library's memory. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (), (before, ()), (), (), (), ()⟩
/-- The 32 bytes of stack and `last` share no byte. -/
theorem apart : Versions.Apart (below start 32) 32 (last.start 0) 8 := by
  have a : below start 32 = 8160#64 := by rw [below, sp]; decide
  have b : last.start 0 = 0x10091988#64 := by decide
  rw [a, b]
  show ∀ i < 8, 32 ≤ (0x10091988#64 + BitVec.ofNat 64 i - 8160#64).toNat
  decide
theorem apartAll : ApartAll [] [(⟨true, below start 32, 32⟩ : Memory.Area), ⟨true, last.start 0, 8⟩] := by
  intro i j hi hj lt
  have hj1 : j < 2 := hj
  obtain rfl : j = 1 := by omega
  obtain rfl : i = 0 := by omega
  exact .inr (.inl apart)
theorem example_ : Example header .fixed true none none () (fun _ _ => True) (fun _ _ => 32) 32 value := by
  refine ⟨0, plan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, .inl rfl, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun, ?_, trivial, by rw [sp]; decide, fun _ => stack, rfl, apartAll, nofun, nofun, apartAll, nofun, nofun, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial, ⟨lastGiven, trivial⟩, trivial, trivial, trivial⟩
  · intro _
    have data : header.argumentAreas start held = [] := rfl
    refine ⟨by rw [data]; simp, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩
    · exact fun a ma => nomatch ma
    · decide
    · simp [Long]
end OpenDoor.choose.Example

namespace OpenDoor.choose
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- The certificate for the whole function. No function is assumed. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 32) 32 none (fun _ => value) where
  sound := rfl
  settled := nofun
  fair _ := trivial
  outside := by
    refine ⟨⟨nofun, ?_⟩, nofun, nofun⟩
    intro v mv f mf
    obtain rfl := List.mem_singleton.mp mv
    rcases List.mem_cons.mp mf with rfl | mf
    · decide +kernel
    · obtain rfl := List.mem_singleton.mp mf
      decide +kernel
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
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 32) 32 none (fun _ => value) := result
end OpenDoor.choose
end
