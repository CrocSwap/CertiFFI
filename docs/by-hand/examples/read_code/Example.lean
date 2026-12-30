/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.read_code.Proof
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `read_code` in which all premises hold together: the message is the five bytes 1 2 3 4 5 at 0x100000000, above 4 GiB as on Linux. And the whole certificate. -/
noncomputable section
namespace OpenDoor.read_code.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open OpenDoor.read_code.Steps.read_code
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def stored : BitVec (5 * 8) := 0x0504030201#(5 * 8)
def bytes_ : List (BitVec (1 * 8)) := [1, 2, 3, 4, 5]
def page (i : Nat) : BitVec 8 :=
  if 0x100007f0 ≤ i ∧ i < 0x1000081c then wordByte words_ (i - 0x100007f0) else
  if 0x100000000 ≤ i ∧ i < 0x100000005 then stored.extractLsb' (8 * (i - 0x100000000)) 8 else 0#8
def sites : List Nat := (List.range 11).map (0x100007f0 + 4 * ·) ++ [0x1000ba00]
/-- One stretch of 1024 bytes: the message at its start, and the 288 bytes below the stack pointer, 0x100000400, at its end. -/
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
abbrev machine := Platform.Linked.outputEnv page sites home 0x100000000 1024
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 0x100000000 1024 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 0x100000000 ∨ 0x100000000 + 1024 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 5).setIfInBounds 30 home, 0x100000400, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x100007f0#64
theorem sp : start.regs.SP_EL0 = 0x100000400#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (site image i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := site image) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
/-- An instruction stands at the start of the assumed function. Which one doesn't matter, for nothing is said about its code. -/
theorem called : machine.code (0 + BitVec.ofNat 64 0x1000ba00) 0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => 0 + BitVec.ofNat 64 0x1000ba00) (words := fun _ => 0#32) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x100007f0) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x100007f0 by decide +kernel) ▸ h
theorem whole : ByteBudget machine start 0x100000000#64 1024 :=
  Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x100007f0#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
theorem stack : StackGiven 288 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact whole.slice 46 288 (by decide)
theorem inside : mapping.rangeOK 0x100000000 5 = true := WriteGen.range_part (WriteGen.range_of_output writable) (Nat.le_refl _) (by decide)
theorem byte_ : ∀ j : Fin 5, page (0x100000000 + j.val) = stored.extractLsb' (8 * j.val) 8 := by decide +kernel
theorem five : ∀ j : Fin 5, stored.extractLsb' (8 * j.val) 8 = bytes_[j.val]?.getD 0 := by decide +kernel
/-- The library owns four bytes at 0x1000. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (bytes_, ()), (), (), (), (), ()⟩
theorem pointer : arg 64 start 0 = 0x100000000#64 := by decide +kernel
theorem length : arg 64 start 1 = 5#64 := by decide +kernel
theorem readWhole : ReadOK start (memory start) 0x100000000#64 5 stored :=
  Platform.Linked.readElement (d := args) mapping 0x100007f0#64 0x100000000 5 stored rfl inside byte_
/-- What five readable bytes give for a pointer to them. -/
theorem message_ {s : State} (r : ReadOK s (memory s) 0x100000000#64 5 stored) : Access.ReadGrant s 0x100000000#64 bytes_.length ∧ StoreLoop.Words (memory s) 0x100000000#64 1 bytes_ :=
  ⟨⟨⟨r.low, r.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, r.bytes j hj⟩⟩, words_of fun k hk => (r.bytes k hk).trans (congrArg some (five ⟨k, hk⟩))⟩
theorem given : ArrayGiven message machine start bytes_ := by
  refine ⟨?_, ?_, Nat.mod_one _, ?_, fun h => absurd rfl h⟩
  · show (arg 64 start 1).toNat = 5
    rw [length]; rfl
  · show (arg 64 start 0).toNat + 1 * 5 ≤ 2^55
    rw [pointer]; decide
  · intro _
    show Access.ReadGrant start (arg 64 start 0) (1 * 5) ∧ StoreLoop.Words (memory start) (arg 64 start 0) 1 bytes_
    rw [pointer]; exact message_ readWhole
theorem areas_ : header.allAreas 0 start () 288 held = [⟨true, 0x1000002e0#64, 288⟩, ⟨false, 0x100000000#64, 5⟩] := by
  show [(⟨true, below start 288, 288⟩ : Area), ⟨false, arg 64 start 0, 1 * 5⟩] = _
  rw [pointer]; rfl
theorem apart (w : Bool) : ApartAll [] [⟨true, 0x1000002e0#64, 288⟩, ⟨w, 0x100000000#64, 5⟩] := by
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine .inr (.inl ?_)
  show Versions.Apart 0x1000002e0#64 288 0x100000000#64 5
  unfold Versions.Apart
  decide +kernel
theorem example_ : Example header .fixed true none none models allowed (fun _ _ => 288) 288 (exactly value) := by
  refine ⟨0, accessPlan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, ?_, ?_, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, ?_, ?_, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a m _
    cases List.mem_singleton.mp m
    refine ⟨⟨_, called⟩, show (0 + BitVec.ofNat 64 0x1000ba00 : BitVec 64) ≠ home by decide, ?_⟩
    show ∀ c ∈ header.allAreas 0 start () 288 held ++ [], ∀ i < 4, ¬ bytes c.start c.size (0x1000ba00#64 + BitVec.ofNat 64 i)
    rw [areas_]
    intro c mc i hi ⟨j, hj, e⟩
    have e := congrArg BitVec.toNat e
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  · show arg 64 start 0 ≠ 0#64 ∧ (arg 64 start 1).toNat ≤ 8
    rw [pointer, length]; decide
  · exact areas_ ▸ apart false
  · show ApartAll [] [⟨true, below start 288, 288⟩, ⟨true, arg 64 start 0, 1 * 5⟩]
    rw [pointer]; exact apart true
  · exact fun _ => ⟨fun _ _ _ => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
  · refine fun _ => ⟨?_, fun i hi => ⟨i, hi, rfl⟩⟩
    show AwayFrom own (header.allAreas 0 start () 288 held)
    rw [areas_]
    intro a m q ⟨j, hj, e⟩ ⟨i, hi, e2⟩
    have e := congrArg BitVec.toNat (e.symm.trans e2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · intro _
    have one : ∀ a : Area, a ∈ [(⟨false, arg 64 start 0, 1 * 5⟩ : Area)] → 0 < a.size ∧ 2 ^ 32 ≤ a.start.toNat := by
      intro a h
      cases List.mem_singleton.mp h
      exact ⟨by decide, by rw [pointer]; decide⟩
    exact ⟨fun a h => (one a h).1, ⟨fun a h => (one a h).2, show 5 < 2 ^ 32 by decide, ⟨fun _ => show 2 ≤ 5 by decide, trivial⟩⟩, trivial, trivial, nofun⟩
/-- The result of this call, as a number. -/
theorem answer_ : number_ bytes_ = 0x0504030201#64 := by decide +kernel
abbrev from_ : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000200).setIfInBounds 1 0x100000000).setIfInBounds 2 5).setIfInBounds 3 8, 0x100000400, false, 0#2⟩
abbrev v : State := @Platform.Linked.state from_ mapping 0x1000ba00#64
/-- The description of `__memcpy_chk` can be met: the five bytes go to 0x100000200, where 8 are allowed. -/
theorem possible : Says.Possible 256 header.library (.described Library.C.memcpyChkSays) Library.C.memcpyChkModel := by
  have x0 : arg 64 v 0 = 0x100000200#64 := by decide +kernel
  have x1 : arg 64 v 1 = 0x100000000#64 := by decide +kernel
  have x2 : arg 64 v 2 = 5#64 := by decide +kernel
  have x3 : arg 64 v 3 = 8#64 := by decide +kernel
  have b : ByteBudget machine v 0x100000000#64 1024 :=
    Platform.Linked.byteBudget (d := from_) (bytes := page) (sites := sites) (ret := home) 0x1000ba00#64 writable 0x100000000 1024 (by decide) (by decide) (by decide +kernel) rfl
  have g : Access.WriteGrant machine v 0x100000200#64 5 := (Access.WriteGrant.ofByteBudget b).sub 512 5 (by decide)
  have r := message_ (Platform.Linked.readElement (d := from_) mapping 0x1000ba00#64 0x100000000 5 stored rfl inside byte_)
  have areas : (⟨true, below v 256, 256⟩ : Area) :: Library.C.memcpyChkSays.areas 0 v (input (List.replicate 5 0) bytes_) = [⟨true, 0x100000300#64, 256⟩, ⟨true, 0x100000200#64, 5⟩, ⟨false, 0x100000000#64, 5⟩] := by
    show [(⟨true, below v 256, 256⟩ : Area), ⟨true, arg 64 v 0, 1 * 5⟩, ⟨false, arg 64 v 1, 1 * 5⟩] = _
    rw [x0, x1]; rfl
  refine ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun, _, finds (xs := bytes_) x0 x1 (by rw [x2]; rfl) x3 (by decide) (by decide) (by decide) g r.1 r.2, ?_, ?_⟩
  · intro w m
    cases List.mem_singleton.mp m
    simp [RegBits.ok, Ranges.has]
  · show ApartAll [] ((⟨true, below v 256, 256⟩ : Area) :: Library.C.memcpyChkSays.areas 0 v (input (List.replicate 5 0) bytes_))
    rw [areas]
    intro i j hi hj lt
    have hj3 : j < 3 := hj
    have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine .inr (.inl ?_)
    · show Versions.Apart 0x100000300#64 256 0x100000200#64 5
      unfold Versions.Apart; decide +kernel
    · show Versions.Apart 0x100000300#64 256 0x100000000#64 5
      unfold Versions.Apart; decide +kernel
    · show Versions.Apart 0x100000200#64 5 0x100000000#64 5
      unfold Versions.Apart; decide +kernel
  · intro _
    show AwayFrom own ((⟨true, below v 256, 256⟩ : Area) :: Library.C.memcpyChkSays.areas 0 v (input (List.replicate 5 0) bytes_))
    rw [areas]
    intro a m q ⟨j, hj, e⟩ ⟨i, hi, e2⟩
    have e := congrArg BitVec.toNat (e.symm.trans e2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
end OpenDoor.read_code.Example

namespace OpenDoor.read_code
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
/-- THE STATEMENT and its certificate. CONDITIONAL on `__memcpy_chk`: every call with a pointer that is not NULL and at most 8 bytes gives the number that these bytes make, the first one lowest. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => models) [] [] allowed (fun _ _ => 288) 288 none (fun _ => exactly value) where
  sound := rfl
  settled := nofun
  fair _ := ⟨⟨Library.C.memcpyChk_fair, Example.possible⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      cases List.mem_singleton.mp ma; cases e; intro f mf; cases List.mem_singleton.mp mf; decide +kernel
    · intro a ma d md
      cases List.mem_singleton.mp ma; cases List.mem_singleton.mp md
      exact ⟨code, List.mem_cons_self .., 7, by decide +kernel, by decide +kernel⟩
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
end OpenDoor.read_code
end
