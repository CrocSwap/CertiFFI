/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.CopyText.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `copy_text` in which all premises hold together: the text "abcd" at 2^32, the stack below 0x3000, four bytes of the library's own memory at 0x1000. And the whole certificate. -/
noncomputable section
namespace CertiFFI.Card.Tests.CopyText.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged TagEq)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x10000140 ≤ i ∧ i < 0x1000018c then wordByte words_ (i - 0x10000140) else
  if 0x100001c0 ≤ i ∧ i < 0x100001c8 then wordByte [0xd2800080#32, 0xd65f03c0#32] (i - 0x100001c0) else
  if 0x100001f0 ≤ i ∧ i < 0x100001f4 then wordByte [0xd65f03c0#32] (i - 0x100001f0) else
  if 0x10000210 ≤ i ∧ i < 0x10000214 then wordByte [0xd65f03c0#32] (i - 0x10000210) else
  if i = 0x100000000 then 0x61#8 else if i = 0x100000001 then 0x62#8 else
  if i = 0x100000002 then 0x63#8 else if i = 0x100000003 then 0x64#8 else 0#8
/-- The function, and behind it code at the three functions that are called: `mov x0, #4; ret` for `strlen`, right for this one text; `ret` for the other two. -/
def sites : List Nat := (List.range 19).map (0x10000140 + 4 * ·) ++ [0x100001c0, 0x100001c4, 0x100001f0, 0x10000210]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1, 2]

/-- The library's own memory: four bytes at 0x1000 (`errno`), no blocks handed in. -/
def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4
    errno := 0x1000#64
    given := fun _ _ _ => False
    comes := fun _ _ _ _ => False
    whole := Claim.bytes 0x1000#64 4 }

abbrev baseEnv : Env := Platform.Linked.outputEnv page sites home 7632 4656
abbrev machine : Env := { baseEnv with writes := fun q => baseEnv.writes q ∨ own.whole q }

theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 8192 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)

theorem baseSafe : baseEnv.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 7632 ∨ 7632 + 4656 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

theorem tagEq_low {x y : BitVec 64} (hx : x.toNat < 2^56) (hy : y.toNat < 2^56) (h : TagEq x y) : x.toNat = y.toNat := by
  have ht := congrArg BitVec.toNat h
  change (x &&& 72057594037927935#64).toNat = (y &&& 72057594037927935#64).toNat at ht
  rw [BitVec.toNat_and, BitVec.toNat_and] at ht
  have mask : (72057594037927935#64).toNat = 2^56 - 1 := by decide
  rw [mask, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at ht
  exact ht

theorem safe : machine.Safe := by
  refine ⟨baseSafe.region, baseSafe.miss, baseSafe.low, ?_⟩
  intro p w hp j hj ⟨y, hy, htag⟩
  rcases hy with hy | hy
  · exact baseSafe.clear p w hp j hj ⟨y, hy, htag⟩
  · rcases hp with ⟨i, hi, rfl, _⟩
    have hi_bounds : 0x10000140 ≤ i ∧ i < 0x10000214 := by
      have ok : (sites.all fun k => decide (0x10000140 ≤ k ∧ k < 0x10000214)) = true := by decide +kernel
      have ok' : ∀ k ∈ sites, 0x10000140 ≤ k ∧ k < 0x10000214 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using ok
      exact ok' i hi
    have hpx : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat < 2^56 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hy with ⟨k, hk, rfl⟩
    have hyx : (0x1000#64 + BitVec.ofNat 64 k).toNat < 2^56 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have eq := tagEq_low hpx hyx htag
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega

abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 30 home, 0x3000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10000140#64
theorem x0 : start.regs.gpr[0] = 0x100000000#64 := by decide +kernel
theorem sp : start.regs.SP_EL0 = 0x3000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc code.text i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
/-- There is an instruction at each of these places. -/
theorem called (i : Nat) (h : i ∈ sites) : ∃ w, machine.code (0 + BitVec.ofNat 64 i) w :=
  ⟨_, i, h, BitVec.zero_add _, rfl⟩
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x10000140) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000140 by decide +kernel) ▸ h

theorem stack : StackGiven 4656 machine start := by
  have b0 := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000140#64 writable 7632 4656 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨b0.alignBot, b0.alignBits, b0.normal, b0.w16, b0.low, ?_⟩, b0.byte⟩, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  intro q hq
  obtain ⟨y, hy, htag⟩ := b0.inW q hq
  exact ⟨y, .inl hy, htag⟩

def text : List (BitVec (1 * 8)) := [0x61#8, 0x62#8, 0x63#8, 0x64#8, 0#8]
theorem letter (i : Nat) (hi : i < 5) : ReadOK start (memory start) (0x100000000#64 + BitVec.ofNat 64 i) 1 (text[i]'hi) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact Platform.Linked.readElement (d := args) mapping 0x10000140#64 0x100000000 1 0x61 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x10000140#64 0x100000001 1 0x62 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x10000140#64 0x100000002 1 0x63 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x10000140#64 0x100000003 1 0x64 rfl (by decide +kernel) (by decide +kernel)
  · exact Platform.Linked.readElement (d := args) mapping 0x10000140#64 0x100000004 1 0x00 rfl (by decide +kernel) (by decide +kernel)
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

def held : header.Held := ⟨(), (text, ()), (), (), (), (), ()⟩

theorem areas_ : header.allAreas 0 start () 4656 held = [⟨true, 7632#64, 4656⟩, ⟨false, 0x100000000#64, 5⟩] := by
  show [(⟨true, below start 4656, 4656⟩ : Area), ⟨false, arg 64 start 0, 5⟩] = _
  rw [address]; rfl

theorem apart : Versions.Apart 7632#64 4656 0x100000000#64 5 := by
  intro i hi
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem onlyThese : OnlyThese accessPlan [code] := by
  intro p x h
  change (if _ then some _ else none) = some x at h
  split at h
  · rename_i hc
    exact ⟨code, List.mem_cons_self .., _, hc.1, hc.2⟩
  · cases h

theorem example_ : Example header .fixed true none none ((), (), (), ()) allowed (fun _ _ => 4656) 4656 value := by
  refine ⟨0, accessPlan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], .returns ⟨0#64, (), left held, []⟩, fun _ => rfl, .inl rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, nofun, nofun, trivial⟩, nofun, ?_, ?_, ?_, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, ?_, ?_, ?_, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a ma _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl | rfl
    · refine ⟨called 0x100001c0 (by decide +kernel), show (0 + BitVec.ofNat 64 0x100001c0 : BitVec 64) ≠ home by decide, ?_⟩
      show ∀ c ∈ header.allAreas 0 start () 4656 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0x100001c0#64 + BitVec.ofNat 64 i)
      rw [areas_]
      intro c mc i hi ⟨j, hj, e⟩
      have e := congrArg BitVec.toNat e
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
      rcases mc with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
    · refine ⟨called 0x10000210 (by decide +kernel), show (0 + BitVec.ofNat 64 0x10000210 : BitVec 64) ≠ home by decide, ?_⟩
      show ∀ c ∈ header.allAreas 0 start () 4656 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0x10000210#64 + BitVec.ofNat 64 i)
      rw [areas_]
      intro c mc i hi ⟨j, hj, e⟩
      have e := congrArg BitVec.toNat e
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
      rcases mc with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
    · refine ⟨called 0x100001f0 (by decide +kernel), show (0 + BitVec.ofNat 64 0x100001f0 : BitVec 64) ≠ home by decide, ?_⟩
      show ∀ c ∈ header.allAreas 0 start () 4656 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0x100001f0#64 + BitVec.ofNat 64 i)
      rw [areas_]
      intro c mc i hi ⟨j, hj, e⟩
      have e := congrArg BitVec.toNat e
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
      rcases mc with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  · show arg 64 start 0 ≠ 0#64
    rw [address]; decide
  · show ApartAll [] (header.allAreas 0 start () 4656 held ++ [])
    rw [areas_]
    intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact .inr (.inl apart)
  · show ApartAll (oneRoot [] header.arrays) [(⟨true, below start 4656, 4656⟩ : Area), ⟨true, arg 64 start 0, 5⟩]
    rw [address]
    intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact .inr (.inl apart)
  · intro _
    refine ⟨nofun, fun _ => Iff.rfl⟩
  · intro _
    refine ⟨?_, fun i hi => ⟨i, hi, rfl⟩⟩
    show AwayFrom own (header.allAreas 0 start () 4656 held)
    rw [areas_]
    intro a ma q ⟨j, hj, e⟩ ⟨i, hi, e2⟩
    have e := congrArg BitVec.toNat (e.symm.trans e2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · intro _
    refine ⟨⟨⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩,
      nofun, List.nodup_nil, fun q hq => ⟨q, .inr hq, rfl⟩⟩, onlyThese⟩
  · intro _
    have data : header.argumentAreas start held = [⟨false, 0x100000000#64, 5⟩] := by
      show [(⟨false, arg 64 start 0, 5⟩ : Area)] = _
      rw [address]
    refine ⟨by rw [data]; simp, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩
    · show ∀ a ∈ [(⟨false, arg 64 start 0, 5⟩ : Area)], 2^32 ≤ a.start.toNat
      rw [address]; simp
    · show 5 + 0 < 2^32
      decide
    · simp [Long, held, text]

end CertiFFI.Card.Tests.CopyText.Example

namespace CertiFFI.Card.Tests.CopyText
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000

/-- The certificate for the whole function. CONDITIONAL on `strlen`, `malloc`, and `memcpy`. -/
theorem result : Statement value where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      rcases ma with rfl | rfl | rfl <;> cases e <;> intro f mf <;> cases List.mem_singleton.mp mf <;> decide +kernel
    · intro a ma d md
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      rcases ma with rfl | rfl | rfl
      · simp only [Assumption.everywhere, strlen, List.append_nil, List.mem_singleton] at md
        subst md
        exact ⟨code, List.mem_cons_self .., 5, by decide, by decide +kernel⟩
      · simp only [Assumption.everywhere, malloc, List.append_nil, List.mem_singleton] at md
        subst md
        exact ⟨code, List.mem_cons_self .., 8, by decide, by decide +kernel⟩
      · simp only [Assumption.everywhere, memcpy, List.append_nil, List.mem_singleton] at md
        subst md
        exact ⟨code, List.mem_cons_self .., 13, by decide, by decide +kernel⟩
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
    | 1, h => cases h; cases p
    | 2, h => cases h; cases p
    | k + 3, h => cases h
  works _ := works

/-- One ordinary call meets every condition. That the assumptions on `strlen`, `malloc`, and `memcpy` are true in it is not shown. -/
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .fixed true none none ((), (), (), ()) allowed (fun _ _ => 4656) 4656 value := result.returns
theorem Example.runs : Statement value := result
end CertiFFI.Card.Tests.CopyText
end
