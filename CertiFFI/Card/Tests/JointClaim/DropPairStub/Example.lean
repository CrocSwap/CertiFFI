/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.DropPairStub.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `drop_pair` in which all premises hold together: a pair at 2^32 whose text stands in a block of 8 bytes at 2^32 + 256, so two blocks are handed over; the stack below 0x3000, four bytes of the library's own memory at 0x1000. And the whole certificate. -/
noncomputable section
namespace CertiFFI.Card.Tests.DropPairStub.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged TagEq untag)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
abbrev base : BitVec 64 := 0x10000000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x100005f0 ≤ i ∧ i < 0x1000061c then wordByte words_ (i - 0x100005f0) else
  if 0x100004f0 ≤ i ∧ i < 0x100004f4 then wordByte [0xd65f03c0#32] (i - 0x100004f0) else
  if i = 0x100000001 ∨ i = 0x100000004 then 1#8 else 0#8
/-- The function, and one `ret` where `free` begins. -/
def sites : List Nat := (List.range 11).map (0x100005f0 + 4 * ·) ++ [0x100004f0]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1, 2]

/-- The library's own memory: four bytes at 0x1000 (`errno`), plus the two blocks that are handed over: the pair and its text. -/
def own : Own :=
  { bytes := fun _ => Claim.bytes 0x1000#64 4
    errno := 0x1000#64
    given := fun _ p m => (p = 0x100000000#64 ∧ m = 16) ∨ (p = 0x100000100#64 ∧ m = 8)
    comes := fun _ _ _ _ => False
    whole := fun q => Claim.bytes 0x1000#64 4 q ∨ Claim.bytes 0x100000000#64 16 q ∨ Claim.bytes 0x100000100#64 8 q }

abbrev baseEnv : Env := Platform.Linked.outputEnv page sites home 7648 4640
abbrev machine : Env := { baseEnv with writes := fun q => baseEnv.writes q ∨ own.whole q }

theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 8192 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)

theorem baseSafe : baseEnv.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 7648 ∨ 7648 + 4640 ≤ i)) = true := by decide +kernel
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
    have hi_bounds : 0x100004f0 ≤ i ∧ i < 0x1000061c := by
      have ok : (sites.all fun k => decide (0x100004f0 ≤ k ∧ k < 0x1000061c)) = true := by decide +kernel
      have ok' : ∀ k ∈ sites, 0x100004f0 ≤ k ∧ k < 0x1000061c := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using ok
      exact ok' i hi
    have hpx : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat < 2^56 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hy with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have hyx : (0x1000#64 + BitVec.ofNat 64 k).toNat < 2^56 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have eq := tagEq_low hpx hyx htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega
    · have hyx : (0x100000000#64 + BitVec.ofNat 64 k).toNat < 2^56 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have eq := tagEq_low hpx hyx htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega
    · have hyx : (0x100000100#64 + BitVec.ofNat 64 k).toNat < 2^56 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have eq := tagEq_low hpx hyx htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega

abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 30 home, 0x3000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x100005f0#64
theorem x0 : start.regs.gpr[0] = 0x100000000#64 := by decide +kernel
theorem sp : start.regs.SP_EL0 = 0x3000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc (code base).pc (code base).text i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc (code base).text) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
/-- There is an instruction at each of these places. -/
theorem called (i : Nat) (h : i ∈ sites) : ∃ w, machine.code (BitVec.ofNat 64 i) w :=
  ⟨_, i, h, rfl, rfl⟩
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x100005f0) rfl checked (by decide +kernel)
  exact (show Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x100005f0 by decide +kernel) ▸ h

theorem stack : StackGiven 4640 machine start := by
  have b0 := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x100005f0#64 writable 7648 4640 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨b0.alignBot, b0.alignBits, b0.normal, b0.w16, b0.low, ?_⟩, b0.byte⟩, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  intro q hq
  obtain ⟨y, hy, htag⟩ := b0.inW q hq
  exact ⟨y, .inl hy, htag⟩

theorem pair16 : ReadOK start (memory start) 0x100000000#64 16 0x100000100#128 :=
  Platform.Linked.readElement (d := args) mapping 0x100005f0#64 0x100000000 16 0x100000100#128 rfl (by decide +kernel) (by decide +kernel)

theorem address : arg 64 start 0 = 0x100000000#64 := x0

def held : header.Held := ⟨((#v[0x100000100#64], ()), ()), (), (), (), (), (), ()⟩

theorem given : BlockGiven ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩ machine start held.blocks.1 := by
  refine ⟨?_, ?_, ?_, ?_, nofun⟩
  · show arg 64 start 0 ≠ 0; rw [address]; decide
  · show (arg 64 start 0).toNat + 16 ≤ 2^55; rw [address]; decide
  · show (arg 64 start 0).toNat % 8 = 0; rw [address]; decide
  · intro _
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
    · show (arg 64 start 0).toNat + 16 ≤ 2^55; rw [address]; decide
    · intro j hj
      show IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset start) (arg 64 start 0 + BitVec.ofNat 64 j)
      rw [address]; exact pair16.normal j hj
    · intro j hj
      show (memory start (arg 64 start 0 + BitVec.ofNat 64 j)).isSome = true
      rw [address, pair16.bytes j hj]; rfl
    · intro i hi j hj
      have hi1 : i = 0 := Nat.lt_one_iff.mp hi
      have hj8 : j < 8 := hj
      subst hi1
      show memory start (arg 64 start 0 + BitVec.ofNat 64 (0 + 8 * 0) + BitVec.ofNat 64 j) = some ((0x100000100#64).extractLsb' (8 * j) 8)
      rw [address, show (0x100000000#64 + BitVec.ofNat 64 (0 + 8 * 0) : BitVec 64) = 0x100000000#64 by decide]
      rw [pair16.bytes j (by omega)]
      exact (by decide : ∀ j < 8, some ((0x100000100#128).extractLsb' (8 * j) 8) = some ((0x100000100#64).extractLsb' (8 * j) 8)) j hj8
    · intro i hi; simp [Ranges.has]

theorem handed_ : handedAt header places (header.seen start) held = [(0x100000000#64, 16), (0x100000100#64, 0)] := by
  refine (handed_same (show arg 64 start 0 ≠ 0#64 by rw [address]; decide)).trans ?_
  show (arg 64 start 0, 16) :: (if 0x100000100#64 = 0#64 then [] else [(0x100000100#64, 0)]) = _
  rw [address]; rfl

theorem areas_ : header.allAreas base start () 4640 held = [⟨true, 7648#64, 4640⟩, ⟨false, 0x100000000#64, 16⟩] := by
  show [(⟨true, below start 4640, 4640⟩ : Memory.Area), ⟨false, arg 64 start 0, 16⟩] = _
  rw [address]; rfl

theorem apart : Versions.Apart 7648#64 4640 0x100000000#64 16 := by
  intro i hi
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem onlyThese : OnlyThese (accessPlan base) [code base] := by
  intro p x h
  change (if _ then some _ else none) = some x at h
  split at h
  · rename_i hc
    exact ⟨code base, List.mem_cons_self .., _, hc.1, hc.2⟩
  · cases h

theorem example_ : Example header .anywhere true none none ((), ()) (fun _ _ => True) (fun _ _ => 4640) 4640 (exactly value) (handedAt header places) := by
  have hs : header.handed (handedAt header places (header.seen start) held) = [(0x100000000#64, 16), (0x100000100#64, 0)] := handed_
  refine ⟨base, accessPlan base, machine, start, own, (), held, ⟨by decide, by decide⟩, loaded (by decide) (by decide) fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, ?_, trivial, by rw [sp]; decide, fun _ => stack, rfl, ?_, fun _ => by unfold Header.Small; decide, nofun, ?_, ?_, ?_, ?_, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a m _
    cases List.mem_singleton.mp m
    refine ⟨called 0x100004f0 (by decide +kernel), show (base + BitVec.ofNat 64 0x4f0 : BitVec 64) ≠ home by decide, ?_⟩
    show ∀ c ∈ header.allAreas base start () 4640 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0x100004f0#64 + BitVec.ofNat 64 i)
    rw [areas_]
    intro c mc i hi ⟨j, hj, e⟩
    have e := congrArg BitVec.toNat e
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
  · exact ⟨nofun, nofun, trivial, trivial, nofun, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · show ApartAll [] (header.allAreas base start () 4640 held ++ [])
    rw [areas_]
    intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact .inr (.inl apart)
  · show ApartAll (oneRoot header.blocks header.arrays) [(⟨true, below start 4640, 4640⟩ : Memory.Area), ⟨true, arg 64 start 0, 16⟩]
    rw [address]
    intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact .inr (.inl apart)
  · intro _
    refine ⟨nofun, ?_⟩
    rw [hs]
    intro q
    change (Claim.bytes 0x1000#64 4 q ∨ Claim.bytes 0x100000000#64 16 q ∨ Claim.bytes 0x100000100#64 8 q) ↔ Claim.bytes 0x1000#64 4 q ∨ ∃ b ∈ [(0x100000000#64, 16), (0x100000100#64, 0)], own.Block [] b.1 q
    constructor
    · rintro (h | h | h)
      · exact .inl h
      · exact .inr ⟨(0x100000000#64, 16), List.mem_cons_self .., 16, .inl ⟨rfl, rfl⟩, h⟩
      · exact .inr ⟨(0x100000100#64, 0), List.mem_cons_of_mem _ (List.mem_cons_self ..), 8, .inr ⟨rfl, rfl⟩, h⟩
    · rintro (h | ⟨b, _, m, ⟨h1, h2⟩ | ⟨h1, h2⟩, hb⟩)
      · exact .inl h
      · rw [h1, h2] at hb; exact .inr (.inl hb)
      · rw [h1, h2] at hb; exact .inr (.inr hb)
  · intro _
    rw [hs]
    refine ⟨⟨?_, ?_⟩, fun i hi => ⟨i, hi, rfl⟩⟩
    · intro a ma q ⟨j, hj, eq⟩ hq
      cases List.mem_singleton.mp ma
      have hjs : j < 4640 := hj
      rcases hq with ⟨i, hi, eq2⟩ | ⟨i, hi, eq2⟩ | ⟨i, hi, eq2⟩
      · have e := congrArg BitVec.toNat (eq.symm.trans eq2)
        simp only [below, sp, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega
      · have e := congrArg BitVec.toNat (eq.symm.trans eq2)
        simp only [below, sp, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega
      · have e := congrArg BitVec.toNat (eq.symm.trans eq2)
        simp only [below, sp, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega
    · rw [areas_]
      intro a ma
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      rcases ma with rfl | rfl
      · left
        intro q ⟨j, hj, eq⟩ hq
        have hjs : j < 4640 := hj
        rcases hq with ⟨i, hi, eq2⟩ | ⟨i, hi, eq2⟩ | ⟨i, hi, eq2⟩
        · have e := congrArg BitVec.toNat (eq.symm.trans eq2)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega
        · have e := congrArg BitVec.toNat (eq.symm.trans eq2)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega
        · have e := congrArg BitVec.toNat (eq.symm.trans eq2)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega
      · right
        exact ⟨(0x100000000#64, 16), List.mem_cons_self .., fun _ h => h⟩
  · intro _
    rw [hs]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, onlyThese⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rintro p m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by decide, by decide⟩
      · rintro p m k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> first | rfl | exact absurd h (by decide)
      · rintro p m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) q ⟨i, hi, eq⟩ ⟨j, hj, eq2⟩ <;>
        · have e := congrArg BitVec.toNat (eq.symm.trans eq2)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega
      · rintro p m p' k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hne <;> first
          | exact absurd rfl hne
          | (rintro q ⟨i, hi, eq⟩ ⟨j, hj, eq2⟩
             have e := congrArg BitVec.toNat (eq.symm.trans eq2)
             simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega)
    · intro b mb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mb
      rcases mb with rfl | rfl
      · exact ⟨by decide, 16, Nat.le_refl _, by decide, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨by decide, 8, Nat.zero_le _, by decide, .inr ⟨rfl, rfl⟩⟩
    · decide
    · intro q hq
      exact ⟨q, .inr hq, rfl⟩
  · intro _
    have data : header.argumentAreas start held = [⟨false, 0x100000000#64, 16⟩] := by
      show [(⟨false, arg 64 start 0, 16⟩ : Memory.Area)] = _
      rw [address]
    refine ⟨by rw [data]; simp, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩
    · show ∀ a ∈ [(⟨false, arg 64 start 0, 16⟩ : Memory.Area)], 2^32 ≤ a.start.toNat
      rw [address]; simp
    · show 16 + 0 < 2^32
      decide
    · trivial

end CertiFFI.Card.Tests.DropPairStub.Example

namespace CertiFFI.Card.Tests.DropPairStub
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000

/-- The stub lies in front of the function, for each load address. -/
theorem beside (base : BitVec 64) (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) : Through.Apart (base + BitVec.ofNat 64 0x4f0) [code base] := by
  intro f mem
  cases List.mem_singleton.mp mem
  refine .inl ?_
  rw [pc_at, show Layout.pc 0x5f0#64 listing 0 = 0x5f0#64 from by decide +kernel, BitVec.toNat_add, BitVec.toNat_add]
  show (base.toNat + 0x4f0) % 2^64 + 4 ≤ (base.toNat + 0x5f0) % 2^64
  omega
/-- The certificate for the whole function. CONDITIONAL on `free`. -/
theorem result : Statement value where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, trivial⟩
  outside := by
    intro base page low
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a m d e
      cases List.mem_singleton.mp m
      cases e
      intro f mf
      cases List.mem_singleton.mp mf
      exact beside base page low _ (List.mem_singleton_self _)
    · intro a m d md
      cases List.mem_singleton.mp m
      simp only [Assumption.everywhere, free, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at md
      rcases md with rfl | rfl
      · exact ⟨code base, List.mem_cons_self .., 5, (by decide : 6 < 11), ((pc_at base 5).trans (congrArg (base + ·) (by decide +kernel))).symm⟩
      · exact ⟨code base, List.mem_cons_self .., 7, (by decide : 8 < 11), ((pc_at base 7).trans (congrArg (base + ·) (by decide +kernel))).symm⟩
  aligned := fun base _ _ => (by decide +kernel : (((List.range 11).all fun i => width i == Claim.align (listing.op i)) && true) = true)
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
  works := fun _ base _ low => works base low

/-- One ordinary call meets every condition. That the assumption on `free` is true in it is not shown. -/
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .anywhere true none none ((), ()) (fun _ _ => True) (fun _ _ => 4640) 4640 (exactly value) (handedAt header places) := result.returns
theorem Example.runs : Statement value := result
end CertiFFI.Card.Tests.DropPairStub
end
