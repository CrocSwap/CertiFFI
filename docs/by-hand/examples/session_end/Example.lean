/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.session_end.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `session_end` in which all premises hold together: a struct of 40 bytes at 0x100000000, above 4 GiB as on Linux. And the whole certificate. -/
noncomputable section
namespace OpenDoor.session_end.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open OpenDoor.session_end.Steps.session_end
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def page (i : Nat) : BitVec 8 := if 0x10000830 ≤ i ∧ i < 0x1000085c then wordByte words_ (i - 0x10000830) else 0#8
def sites : List Nat := (List.range 11).map (0x10000830 + 4 * ·) ++ [0x1000b980]
/-- Written are the 40 bytes at 0x100000000 and the 288 below the stack pointer, 0x100000400, in one stretch of 1024 bytes. -/
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
abbrev machine := Platform.Linked.outputEnv page sites home 0x100000000 1024
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 0x100000000 1024 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 0x100000000 ∨ 0x100000000 + 1024 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 30 home, 0x100000400, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10000830#64
theorem sp : start.regs.SP_EL0 = 0x100000400#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (site image i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := site image) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
/-- An instruction stands at the start of the assumed function. Which one doesn't matter, for nothing is said about its code. -/
theorem called : machine.code (0 + BitVec.ofNat 64 0x1000b980) 0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => 0 + BitVec.ofNat 64 0x1000b980) (words := fun _ => 0#32) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x10000830) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000830 by decide +kernel) ▸ h
theorem whole : ByteBudget machine start 0x100000000#64 1024 :=
  Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000830#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
theorem all : Access.WriteGrant machine start 0x100000000#64 1024 := .ofByteBudget whole
theorem stack : StackGiven 288 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact whole.slice 46 288 (by decide)
/-- The library owns four bytes at 0x1000. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (List.replicate 5 0, ()), (), (), (), (), ()⟩
theorem pointer : arg 64 start 0 = 0x100000000#64 := by decide +kernel
theorem given : ArrayGiven session machine start (List.replicate 5 0) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · show (arg 64 start 0).toNat + 8 * 5 ≤ 2^55
    rw [pointer]; decide
  · show (arg 64 start 0).toNat % 8 = 0
    rw [pointer]; rfl
  · rintro (h | h) <;> cases h
  · intro _
    show Access.WriteGrant machine start (arg 64 start 0) (8 * 5)
    rw [pointer]
    have g := all.sub 0 40 (by decide)
    rwa [BitVec.add_zero] at g
theorem areas_ : header.allAreas 0 start () 288 held = [⟨true, 0x1000002e0#64, 288⟩, ⟨true, 0x100000000#64, 40⟩] := by
  show [(⟨true, below start 288, 288⟩ : Area), ⟨true, arg 64 start 0, 8 * 5⟩] = _
  rw [pointer]; rfl
theorem apart : ApartAll [] [⟨true, 0x1000002e0#64, 288⟩, ⟨true, 0x100000000#64, 40⟩] := by
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine .inr (.inl ?_)
  show Versions.Apart 0x1000002e0#64 288 0x100000000#64 40
  unfold Versions.Apart
  decide +kernel
theorem example_ : Example header .fixed true none none models allowed (fun _ _ => 288) 288 (exactly value) := by
  refine ⟨0, accessPlan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, ?_, ?_, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, ?_, ?_, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a m _
    cases List.mem_singleton.mp m
    refine ⟨⟨_, called⟩, show (0 + BitVec.ofNat 64 0x1000b980 : BitVec 64) ≠ home by decide, ?_⟩
    show ∀ c ∈ header.allAreas 0 start () 288 held ++ [], ∀ i < 4, ¬ bytes c.start c.size (0x1000b980#64 + BitVec.ofNat 64 i)
    rw [areas_]
    intro c mc i hi ⟨j, hj, e⟩
    have e := congrArg BitVec.toNat e
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  · show arg 64 start 0 ≠ 0#64
    rw [pointer]; decide
  · exact areas_ ▸ apart
  · exact areas_ ▸ apart
  · exact fun _ => ⟨fun _ _ _ => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
  · refine fun _ => ⟨?_, fun i hi => ⟨i, hi, rfl⟩⟩
    show AwayFrom own (header.allAreas 0 start () 288 held)
    rw [areas_]
    intro a m q ⟨j, hj, e⟩ ⟨i, hi, e2⟩
    have e := congrArg BitVec.toNat (e.symm.trans e2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · intro _
    have one : ∀ a : Area, a ∈ [(⟨true, arg 64 start 0, 8 * 5⟩ : Area)] → 0 < a.size ∧ 2 ^ 32 ≤ a.start.toNat := by
      intro a h
      cases List.mem_singleton.mp h
      exact ⟨by decide, by rw [pointer]; decide⟩
    exact ⟨fun a h => (one a h).1, ⟨fun a h => (one a h).2, show 40 < 2 ^ 32 by decide, ⟨fun _ => show 2 ≤ 5 by decide, trivial⟩⟩, trivial, trivial, nofun⟩
abbrev from_ : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 32).setIfInBounds 2 0xffffffffffffffff, 0x100000400, false, 0#2⟩
abbrev v : State := @Platform.Linked.state from_ mapping 0x1000b980#64
/-- The description of `__explicit_bzero_chk` can be met: 32 bytes at the struct, and as many are allowed. -/
theorem possible : Says.Possible 256 header.library (.described Library.C.explicitBzeroChkSays) Library.C.explicitBzeroChkModel := by
  have x0 : arg 64 v 0 = 0x100000000#64 := by decide +kernel
  have x1 : arg 64 v 1 = 32#64 := by decide +kernel
  have x2 : arg 64 v 2 = 0xffffffffffffffff#64 := by decide +kernel
  have b : ByteBudget machine v 0x100000000#64 1024 :=
    Platform.Linked.byteBudget (d := from_) (bytes := page) (sites := sites) (ret := home) 0x1000b980#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
  have g : Access.WriteGrant machine v 0x100000000#64 32 := by
    have g := (Access.WriteGrant.ofByteBudget b).sub 0 32 (by decide)
    rwa [BitVec.add_zero] at g
  have areas : (⟨true, below v 256, 256⟩ : Area) :: Library.C.explicitBzeroChkSays.areas 0 v (input (List.replicate 32 0)) = [⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000000#64, 32⟩] := by
    show [(⟨true, below v 256, 256⟩ : Area), ⟨true, arg 64 v 0, 1 * 32⟩] = _
    rw [x0]; rfl
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun, _, finds x0 x1 x2 (by decide) g, ?_, ?_⟩
  · intro w m
    cases List.mem_singleton.mp m
    simp [RegBits.ok, Ranges.has]
  · rw [areas]
    intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    refine .inr (.inl ?_)
    show Versions.Apart 0x100000300#64 256 0x100000000#64 32
    unfold Versions.Apart
    decide +kernel
  · intro _
    rw [areas]
    intro a m q ⟨j, hj, e⟩ ⟨i, hi, e2⟩
    have e := congrArg BitVec.toNat (e.symm.trans e2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
end OpenDoor.session_end.Example

namespace OpenDoor.session_end
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
/-- THE STATEMENT and its certificate. CONDITIONAL on `__explicit_bzero_chk`: every call with a pointer that is not NULL ends with all 40 bytes 0. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => models) [] [] allowed (fun _ _ => 288) 288 none (fun _ => exactly value) where
  sound := rfl
  settled := nofun
  fair _ := ⟨⟨Library.C.explicitBzeroChk_fair, Example.possible⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      cases List.mem_singleton.mp ma; cases e; intro f mf; cases List.mem_singleton.mp mf; decide +kernel
    · intro a ma d md
      cases List.mem_singleton.mp ma; cases List.mem_singleton.mp md
      exact ⟨code, List.mem_cons_self .., 6, by decide +kernel, by decide +kernel⟩
  aligned := by show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true; decide +kernel
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers k a h p := by
    match k with
    | 0 => cases h; cases p
    | k + 1 => cases h
  works _ := works
/-- One ordinary call meets every condition. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => models) [] [] allowed (fun _ _ => 288) 288 none (fun _ => exactly value) := result
end OpenDoor.session_end
end
