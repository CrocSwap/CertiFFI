/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.RecordNumber.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! The example loads both functions at base 0x80000000.
The five bytes at an odd address contain the text "42" and a zero byte. -/
noncomputable section
namespace CertiFFI.Card.Tests.RecordNumber.Example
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
abbrev home : BitVec 64 := 0x9000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def sizeWords : List (BitVec 32) := (List.range Size.listing.count).map Size.listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x800007b0 ≤ i ∧ i < 0x800007e0 then wordByte words_ (i - 0x800007b0) else
  if 0x800007a0 ≤ i ∧ i < 0x800007a8 then wordByte sizeWords (i - 0x800007a0) else
  if 0x100000001 ≤ i then small[i - 0x100000001]?.getD 0 else 0#8
def sites : List Nat := (List.range 12).map (0x800007b0 + 4 * ·) ++ [0x800007a0, 0x800007a4, 0x80000600]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [3, 4, 5, 6, 7]
abbrev machine := Platform.Linked.outputEnv page sites home 12288 16400
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 12288 20480 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 12288 ∨ 12288 + 16400 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100000001).setIfInBounds 30 home, 0x7010, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x800007b0#64
theorem sp : start.regs.SP_EL0 = 0x7010#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc (code base).pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem size_code : ∀ i < Size.listing.count, machine.code (Layout.pc (Size.code base).pc Size.listing i) (Size.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (Size.code base).pc Size.listing) (words := Size.listing.words) (count := Size.listing.count) (ret := home) (by decide +kernel)
/-- The two listings have different instruction counts. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 12 then (code base).pc else (Size.code base).pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 12 then (code base).width else (Size.code base).width
def plan : AccessPlan := Layout.plan place widths [listing, Size.listing]
theorem fitsPlan : Layout.fits place [listing, Size.listing] = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code base :: header.reaches base) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := [listing, Size.listing]) (t := listing) fitsPlan (List.Mem.head _) fn_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := [listing, Size.listing]) (t := Size.listing) fitsPlan (List.Mem.tail _ (List.Mem.head _)) size_code (by decide +kernel)⟩
theorem called : machine.code (base + BitVec.ofNat 64 0x600) 0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => base + BitVec.ofNat 64 0x600) (words := fun _ => 0#32) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)
theorem enabled : Simd.Enabled start := by
  constructor <;> decide +kernel

theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x800007b0) rfl checked (by decide +kernel)
  exact (show Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x800007b0 by decide +kernel) ▸ h
theorem stack : StackGiven 16400 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x800007b0#64 writable 12288 16400 (by decide) (by decide) (by decide +kernel) rfl

/-- The library owns four bytes at 0x1000. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (), (), (), (small, ()), (), ()⟩

theorem address : record.place.address start = 0x100000001#64 := by
  rw [← pointer]
  decide +kernel

theorem atByte (i : Nat) (hi : i < 5) :
    ReadOK start (memory start) (0x100000001#64 + BitVec.ofNat 64 i) 1 (small[i]'hi) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact Platform.Linked.readElement (d := args) mapping 0x800007b0#64 0x100000001 1 5 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x800007b0#64 0x100000002 1 0 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x800007b0#64 0x100000003 1 52 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x800007b0#64 0x100000004 1 50 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x800007b0#64 0x100000005 1 0 rfl (by decide +kernel) (by decide +kernel)

theorem given : CodedGiven record start small := by
  have bytes (i : Nat) (hi : i < small.length) :
      memory start (record.place.address start + BitVec.ofNat 64 i) = some small[i] := by
    rw [address]
    have b := (atByte i hi).bytes 0 (by decide)
    rw [BitVec.add_zero] at b
    exact b.trans (congrArg some (BitVec.eq_of_toNat_eq (by simp)))
  have low : (record.place.address start).toNat + small.length ≤ 2^55 := by rw [address]; decide
  refine ⟨by rw [address]; decide, small_text.1, low, ⟨⟨low, ?_⟩, ?_⟩, bytes⟩
  · intro i hi
    rw [address]
    have h := (atByte i hi).normal 0 (by decide)
    rwa [BitVec.add_zero] at h
  · intro i hi
    show (memory start _).isSome
    rw [bytes i hi]
    rfl

theorem apart (w : Bool) : ApartAll [] [⟨true, below start 16400, 16400⟩,
    ⟨w, record.place.address start, small.length⟩] := by
  rw [address]
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine .inr (.inl ?_)
  show Versions.Apart 12288#64 16400 0x100000001#64 5
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
    rfl | rfl | rfl | rfl | rfl <;> decide

theorem areas_ : header.allAreas base start () 16400 held = [⟨true, 12288#64, 16400⟩, ⟨false, 0x100000001#64, 5⟩] := by
  show [(⟨true, below start 16400, 16400⟩ : Area), ⟨false, record.place.address start, 5⟩] = _
  rw [address]; rfl

theorem example_ (f : Bytes8 → BitVec 64) : Example header .anywhere true none none (models f)
    (fun _ m => isRecord m.coded.1) (fun _ _ => 16400) 16400 (exactly (value f)) := by
  refine ⟨base, plan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded, safe,
    Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, fun _ => enabled, nofun, ⟨nofun, trivial⟩, nofun, ?_,
    ?_, .inr small_text.2.2, by rw [sp]; decide, fun _ => stack, rfl, apart false, ?_, nofun,
    apart true, ?_, ?_, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a h _
    cases List.mem_singleton.mp h
    refine ⟨⟨_, called⟩, show base + BitVec.ofNat 64 0x600 ≠ home by decide, ?_⟩
    show ∀ c ∈ header.allAreas base start () 16400 held ++ [], ∀ i < 4, ¬ bytes c.start c.size (0x80000600#64 + BitVec.ofNat 64 i)
    rw [areas_]
    intro c mc i hi ⟨j, hj, e⟩
    have e := congrArg BitVec.toNat e
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · exact ⟨nofun, nofun, trivial, rfl, nofun, trivial, trivial, ⟨given, trivial⟩,
      trivial, trivial, trivial, trivial⟩
  · intro _
    unfold Header.Small
    decide +kernel
  · exact fun _ => ⟨fun _ _ _ => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
  · refine fun _ => ⟨?_, fun i hi => ⟨i, hi, rfl⟩⟩
    show AwayFrom own (header.allAreas base start () 16400 held)
    rw [areas_]
    intro a m q ⟨j, hj, e⟩ ⟨i, hi, e2⟩
    have e := congrArg BitVec.toNat (e.symm.trans e2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · intro _
    refine ⟨?_, ⟨nofun, show 0 < 2 ^ 32 by decide, trivial⟩, trivial, trivial, nofun⟩
    intro a h
    cases List.mem_singleton.mp h
    exact show 0 < small.length by decide

end CertiFFI.Card.Tests.RecordNumber.Example

namespace CertiFFI.Card.Tests.RecordNumber
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
set_option maxRecDepth 20000

theorem result : CertifiedJoint header (Choice := Bytes8 → BitVec 64) .anywhere .back models [] [] (fun _ m => isRecord m.coded.1) (fun _ _ => 16400) 16400 none (fun f => exactly (value f)) where
  sound := sound
  settled := by
    intro c h
    cases List.mem_singleton.mp h
    exact settled
  fair := fair
  outside := by
    intro base _ low
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a m d e
      cases List.mem_singleton.mp m
      cases e
      intro fn mf
      change fn ∈ [code base, Size.code base] at mf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mf
      rcases mf with rfl | rfl <;> left
      · change (base + 1536#64).toNat + 4 ≤ (base + 1968#64 + 0#64 + 0#64).toNat
        simp only [BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · change (base + 1536#64).toNat + 4 ≤ (base + 1952#64 + 0#64 + 0#64).toNat
        simp only [BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · intro a m d md
      cases List.mem_singleton.mp m
      cases List.mem_singleton.mp md
      exact ⟨code base, List.mem_cons_self .., 9, by change (10 : Nat) < 12; decide, (atCall base).symm⟩
  aligned := aligned8
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨fun _ => 0, Example.example_ _⟩
  leaves i := i.elim0
  pointers k a h p := by
    match k, h with
    | 0, h => cases h; cases p
    | k + 1, h => cases h
  works f := fun base _ low => works f base low

theorem fits : Statement := result
theorem Example.can_hold : ∃ f : Bytes8 → BitVec 64, Joint.Example header .anywhere true none none (models f)
    (fun _ m => isRecord m.coded.1) (fun _ _ => 16400) 16400 (exactly (value f)) := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Bytes8 → BitVec 64) .anywhere .back models [] [] (fun _ m => isRecord m.coded.1) (fun _ _ => 16400) 16400 none (fun f => exactly (value f)) := result
end CertiFFI.Card.Tests.RecordNumber
end

#print axioms CertiFFI.Card.Tests.RecordNumber.Example.example_
#print axioms CertiFFI.Card.Tests.RecordNumber.result
#print axioms CertiFFI.Card.Tests.RecordNumber.fits
#print axioms CertiFFI.Card.Tests.RecordNumber.Example.can_hold
#print axioms CertiFFI.Card.Tests.RecordNumber.Example.runs

#print axioms CertiFFI.Card.Tests.RecordNumber.words
#print axioms CertiFFI.Card.Tests.RecordNumber.Size.words
#print axioms CertiFFI.Card.Tests.RecordNumber.sound
#print axioms CertiFFI.Card.Tests.RecordNumber.Steps.record_number.path0.body
#print axioms CertiFFI.Card.Tests.RecordNumber.Steps.record_number.vector2.step
#print axioms CertiFFI.Card.Tests.RecordNumber.Steps.record_number.path1.body
#print axioms CertiFFI.Card.Tests.RecordNumber.Steps.record_number.path2.body
#print axioms CertiFFI.Card.Tests.RecordNumber.Steps.record_number.path3.body
#print axioms CertiFFI.Card.Tests.RecordNumber.Steps.record_number.path4.body
#print axioms CertiFFI.Card.Tests.RecordNumber.Size.Steps.record_size.path0.body
