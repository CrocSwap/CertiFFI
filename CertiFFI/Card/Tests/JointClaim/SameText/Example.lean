/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SameText.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
noncomputable section
namespace CertiFFI.Card.Tests.SameText.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Tests.SameText.Steps.same_text
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x400870 ≤ i ∧ i < 0x40088c then wordByte words_ (i - 0x400870) else
  if i = 0x100000000 then 0x61#8 else if i = 0x100000001 then 0x62#8 else if i = 0x100000002 then 0x63#8 else if i = 0x100000003 then 0x64#8 else
  if i = 0x100000010 then 0x61#8 else if i = 0x100000011 then 0x62#8 else if i = 0x100000012 then 0x63#8 else if i = 0x100000013 then 0x65#8 else 0#8
def sites : List Nat := (List.range 7).map (0x400870 + 4 * ·) ++ [0x4091c0]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 7664 528
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 7664 ∨ 7664 + 528 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000010).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x400870#64
theorem x0 : start.regs.gpr[0] = 0x100000000#64 := by decide +kernel
theorem x1 : start.regs.gpr[1] = 0x100000010#64 := by decide +kernel
theorem sp : start.regs.SP_EL0 = 0x2000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (site image i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := site image) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
/-- An instruction stands at the start of the assumed function. Which one doesn't matter, for nothing is said about its code. -/
theorem called : machine.code (0 + BitVec.ofNat 64 0x4091c0) 0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => 0 + BitVec.ofNat 64 0x4091c0) (words := fun _ => 0#32) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x400870) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x400870 by decide +kernel) ▸ h
theorem stack : StackGiven 528 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x400870#64 writable 7664 528 (by decide) (by decide) (by decide +kernel) rfl

def text : List (BitVec (1 * 8)) := [0x61#8, 0x62#8, 0x63#8, 0x64#8, 0#8]
theorem letter (i : Nat) (hi : i < 5) : ReadOK start (memory start) (0x100000000#64 + BitVec.ofNat 64 i) 1 (text[i]'hi) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000000 1 0x61 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000001 1 0x62 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000002 1 0x63 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000003 1 0x64 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000004 1 0x00 rfl (by decide +kernel) (by decide +kernel)
theorem address : arg 64 start 0 = 0x100000000#64 := x0

theorem given : ArrayGiven ⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩ machine start text := by
  have byte : ∀ i (hi : i < 5), memory start (0x100000000#64 + BitVec.ofNat 64 i) = some (text[i]'hi) := by
    intro i hi
    have b := (letter i hi).bytes 0 (by decide)
    rw [BitVec.add_zero] at b
    exact b.trans (congrArg some (BitVec.eq_of_toNat_eq (by simp)))
  refine ⟨⟨[0x61#8, 0x62#8, 0x63#8, 0x64#8], some 0#8, rfl, ?_, .inr ⟨(0, 0), List.mem_singleton.mpr rfl, Nat.le_refl _, Nat.le_refl _⟩⟩, ?_, Nat.mod_one _, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fun h => absurd rfl h⟩
  · intro x m h
    rcases h with h | ⟨r, a, _, c⟩
    · cases h
    · cases List.mem_singleton.mp a
      revert x
      decide
  · show (arg 64 start 0).toNat + 1 * 5 ≤ 2^55
    rw [address]; decide
  · show (arg 64 start 0).toNat + 1 * 5 ≤ 2^55
    rw [address]; decide
  · intro j hj
    have hj5 : j < 5 := hj
    show IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset start) (arg 64 start 0 + BitVec.ofNat 64 j)
    rw [address]
    have n := (letter j hj5).normal 0 (by decide)
    rwa [BitVec.add_zero] at n
  · intro j hj
    have hj5 : j < 5 := hj
    show (memory start (arg 64 start 0 + BitVec.ofNat 64 j)).isSome
    rw [address, byte j hj5]; rfl
  · intro i hi j hj
    have hi5 : i < 5 := hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    show memory start (arg 64 start 0 + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 0) = _
    rw [address, Nat.one_mul, BitVec.add_zero, byte i hi5, List.getElem?_eq_getElem hi]
    exact congrArg some (BitVec.eq_of_toNat_eq (by simp; rfl))

def second : List (BitVec (1 * 8)) := [0x61#8, 0x62#8, 0x63#8, 0x65#8, 0#8]
theorem letterB (i : Nat) (hi : i < 5) : ReadOK start (memory start) (0x100000010#64 + BitVec.ofNat 64 i) 1 (second[i]'hi) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000010 1 0x61 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000011 1 0x62 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000012 1 0x63 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000013 1 0x65 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x400870#64 0x100000014 1 0x00 rfl (by decide +kernel) (by decide +kernel)
theorem addressB : arg 64 start 1 = 0x100000010#64 := x1

theorem givenB : ArrayGiven ⟨1, .reg 1, .upTo [(0, 0)] none, .read⟩ machine start second := by
  have byte : ∀ i (hi : i < 5), memory start (0x100000010#64 + BitVec.ofNat 64 i) = some (second[i]'hi) := by
    intro i hi
    have b := (letterB i hi).bytes 0 (by decide)
    rw [BitVec.add_zero] at b
    exact b.trans (congrArg some (BitVec.eq_of_toNat_eq (by simp)))
  refine ⟨⟨[0x61#8, 0x62#8, 0x63#8, 0x65#8], some 0#8, rfl, ?_, .inr ⟨(0, 0), List.mem_singleton.mpr rfl, Nat.le_refl _, Nat.le_refl _⟩⟩, ?_, Nat.mod_one _, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, fun h => absurd rfl h⟩
  · intro x m h
    rcases h with h | ⟨r, a, _, c⟩
    · cases h
    · cases List.mem_singleton.mp a
      revert x
      decide
  · show (arg 64 start 1).toNat + 1 * 5 ≤ 2^55
    rw [addressB]; decide
  · show (arg 64 start 1).toNat + 1 * 5 ≤ 2^55
    rw [addressB]; decide
  · intro j hj
    have hj5 : j < 5 := hj
    show IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset start) (arg 64 start 1 + BitVec.ofNat 64 j)
    rw [addressB]
    have n := (letterB j hj5).normal 0 (by decide)
    rwa [BitVec.add_zero] at n
  · intro j hj
    have hj5 : j < 5 := hj
    show (memory start (arg 64 start 1 + BitVec.ofNat 64 j)).isSome
    rw [addressB, byte j hj5]; rfl
  · intro i hi j hj
    have hi5 : i < 5 := hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    show memory start (arg 64 start 1 + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 0) = _
    rw [addressB, Nat.one_mul, BitVec.add_zero, byte i hi5, List.getElem?_eq_getElem hi]
    exact congrArg some (BitVec.eq_of_toNat_eq (by simp; rfl))

/-- The library's own memory: four bytes at 0x1000, `errno` in them. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (text, second, ()), (), (), (), (), ()⟩
theorem areas_ : header.allAreas 0 start () 528 held = [⟨true, 7664#64, 528⟩, ⟨false, 0x100000000#64, 5⟩, ⟨false, 0x100000010#64, 5⟩] := by
  show [(⟨true, below start 528, 528⟩ : Area), ⟨false, arg 64 start 0, 5⟩, ⟨false, arg 64 start 1, 5⟩] = _
  rw [address, addressB]; rfl
theorem apart : Versions.Apart 7664#64 528 0x100000000#64 5 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem apartB : Versions.Apart 7664#64 528 0x100000010#64 5 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem apartAB : Versions.Apart 0x100000000#64 5 0x100000010#64 5 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem example_ : Example header .fixed true none none ((), ()) allowed (fun _ _ => 528) 528 (exactly value) := by
  have ends : header.errnoArea own = [] := rfl
  refine ⟨0, accessPlan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, ?_, ⟨by exact (show arg 64 start 0 ≠ 0#64 by rw [address]; decide), by exact (show arg 64 start 1 ≠ 0#64 by rw [addressB]; decide)⟩, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, ?_, ?_, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a m _
    cases List.mem_singleton.mp m
    refine ⟨⟨_, called⟩, show (0 + BitVec.ofNat 64 0x4091c0 : BitVec 64) ≠ home by decide, ?_⟩
    show ∀ c ∈ header.allAreas 0 start () 528 held ++ [], ∀ i < 4, ¬ bytes c.start c.size (0x4091c0#64 + BitVec.ofNat 64 i)
    rw [areas_]
    intro c mc i hi ⟨j, hj, e⟩
    have e := congrArg BitVec.toNat e
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, ⟨given, givenB, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  · show ApartAll [] (header.allAreas 0 start () 528 held ++ [])
    rw [areas_]
    intro i j hi hj lt
    have bound : j < 3 := hj
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr (.inl apart)
    · exact .inr (.inl apartB)
    · exact .inr (.inl apartAB)
  · show ApartAll (oneRoot [] header.arrays) [(⟨true, below start 528, 528⟩ : Area), ⟨true, arg 64 start 0, 5⟩, ⟨true, arg 64 start 1, 5⟩]
    rw [address, addressB]
    intro i j hi hj lt
    have bound : j < 3 := hj
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr (.inl apart)
    · exact .inr (.inl apartB)
    · exact .inr (.inl apartAB)
  · exact fun _ => ⟨fun _ _ _ => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
  · refine fun _ => ⟨?_, fun i hi => ⟨i, hi, rfl⟩⟩
    show AwayFrom own (header.allAreas 0 start () 528 held)
    rw [areas_]
    intro a m q ⟨j, hj, e⟩ ⟨i, hi, e2⟩
    have e := congrArg BitVec.toNat (e.symm.trans e2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · intro _
    have data : header.argumentAreas start held = [⟨false, 0x100000000#64, 5⟩, ⟨false, 0x100000010#64, 5⟩] := by
      show [(⟨false, arg 64 start 0, 5⟩ : Area), ⟨false, arg 64 start 1, 5⟩] = _
      rw [address, addressB]
    refine ⟨by rw [data]; simp, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩
    · show ∀ a ∈ [(⟨false, arg 64 start 0, 5⟩ : Area), ⟨false, arg 64 start 1, 5⟩], 2^32 ≤ a.start.toNat
      rw [address, addressB]; simp
    · show 5 + (5 + 0) < 2^32
      decide
    · simp [Long, held, text, second]

end CertiFFI.Card.Tests.SameText.Example

namespace CertiFFI.Card.Tests.SameText
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- The certificate for the whole function. CONDITIONAL on `strcmp`. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] allowed (fun _ _ => 528) 528 none (fun _ => exactly value) where
  sound := rfl
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a m d e
      cases List.mem_singleton.mp m
      cases e
      intro f mf
      cases List.mem_singleton.mp mf
      decide +kernel
    · intro a m d md
      cases List.mem_singleton.mp m
      cases List.mem_singleton.mp md
      exact ⟨code, List.mem_cons_self .., 2, by decide, by decide +kernel⟩
  aligned := by show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true; decide +kernel
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers k a h p := by
    match k, h with
    | 0, h => cases h; cases p
    | k + 1, h => cases h
  works _ := works
/-- One ordinary call meets every condition. That the assumption on `strcmp` is true in it is not shown. -/
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .fixed true none none ((), ()) allowed (fun _ _ => 528) 528 (exactly value) := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] allowed (fun _ _ => 528) 528 none (fun _ => exactly value) := result
#print axioms result
#print axioms Example.can_hold
#print axioms Example.runs
end CertiFFI.Card.Tests.SameText
end
