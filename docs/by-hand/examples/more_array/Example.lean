/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.more_array.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.JointClaimMoves
/-! One call of `more_array` in which all premises hold together: a block at 2^32 with the numbers 7 and 9, the stack below 0x3000, four bytes of the library's own memory at 0x1000 and 64 at 0x1100. The whole certificate. And in the same call `more_array` comes to its call of `reallocarray` with this block, and a new block of 64 bytes fits. -/
noncomputable section
namespace OpenDoor.more_array.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged TagEq)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The call -/
abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x10000830 ≤ i ∧ i < 0x1000084c then wordByte words_ (i - 0x10000830) else
  if 0x100083f0 ≤ i ∧ i < 0x100083f4 then wordByte [0xd65f03c0#32] (i - 0x100083f0) else
  if i = 0x100000000 then 7#8 else if i = 0x100000008 then 9#8 else 0#8
/-- The function, and one `ret` where `reallocarray` begins. -/
def sites : List Nat := (List.range 7).map (0x10000830 + 4 * ·) ++ [0x100083f0]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1, 2]

/-- The library's own memory: four bytes for `errno`, 64 bytes for blocks. -/
def pool (q : BitVec 64) := Claim.bytes 0x1000#64 4 q ∨ Claim.bytes 0x1100#64 64 q
/-- One block is given out: the caller's. -/
def own : Own :=
  { bytes := fun _ => pool, errno := 0x1000#64, given := fun _ p m => p = 0x100000000#64 ∧ m = 16, comes := fun _ _ _ _ => False,
    whole := fun q => pool q ∨ Claim.bytes 0x100000000#64 16 q }

abbrev baseEnv : Env := Platform.Linked.outputEnv page sites home 7664 4624
abbrev machine : Env := { baseEnv with writes := fun q => baseEnv.writes q ∨ own.whole q }

theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 8192 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem baseSafe : baseEnv.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 7664 ∨ 7664 + 4624 ≤ i)) = true := by decide +kernel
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
    have hi_bounds : 0x10000830 ≤ i ∧ i < 0x100083f4 := by
      have ok : (sites.all fun k => decide (0x10000830 ≤ k ∧ k < 0x100083f4)) = true := by decide +kernel
      have ok' : ∀ k ∈ sites, 0x10000830 ≤ k ∧ k < 0x100083f4 := by simpa only [List.all_eq_true, decide_eq_true_eq] using ok
      exact ok' i hi
    have hpx : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat < 2^56 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hy with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ <;>
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega

abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 30 home, 0x3000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10000830#64
theorem address : arg 64 start 0 = 0x100000000#64 := by decide +kernel
theorem sp : start.regs.SP_EL0 = 0x3000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc code.text i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem called : ∃ w, machine.code (0 + BitVec.ofNat 64 0x100083f0) w := ⟨_, 0x100083f0, by decide +kernel, BitVec.zero_add _, rfl⟩
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x10000830) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000830 by decide +kernel) ▸ h

theorem stack : StackGiven 4624 machine start := by
  have b0 := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000830#64 writable 7664 4624 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨b0.alignBot, b0.alignBits, b0.normal, b0.w16, b0.low, ?_⟩, b0.byte⟩, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  intro q hq
  obtain ⟨y, hy, htag⟩ := b0.inW q hq
  exact ⟨y, .inl hy, htag⟩

theorem two : ReadOK start (memory start) 0x100000000#64 16 0x90000000000000007#128 :=
  Platform.Linked.readElement (d := args) mapping 0x10000830#64 0x100000000 16 0x90000000000000007#128 rfl (by decide +kernel) (by decide +kernel)
def held : header.Held := ⟨((#v[7#64, 9#64], ()), ()), (), (), (), (), (), ()⟩

theorem given : BlockGiven numbers machine start held.blocks.1 := by
  refine ⟨?_, ?_, ?_, ?_, nofun⟩
  · show arg 64 start 0 ≠ 0; rw [address]; decide
  · show (arg 64 start 0).toNat + 16 ≤ 2^55; rw [address]; decide
  · show (arg 64 start 0).toNat % 8 = 0; rw [address]; decide
  · intro _
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
    · show (arg 64 start 0).toNat + 16 ≤ 2^55; rw [address]; decide
    · intro j hj
      show IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset start) (arg 64 start 0 + BitVec.ofNat 64 j)
      rw [address]; exact two.normal j hj
    · intro j hj
      show (memory start (arg 64 start 0 + BitVec.ofNat 64 j)).isSome = true
      rw [address, two.bytes j hj]; rfl
    · intro i hi j hj
      have hi2 : i < 2 := hi
      have hj8 : j < 8 := hj
      show memory start (arg 64 start 0 + BitVec.ofNat 64 (0 + 8 * i) + BitVec.ofNat 64 j) = some ((#v[7#64, 9#64])[i].extractLsb' (8 * j) 8)
      rw [address, BitVec.add_assoc, ← BitVec.ofNat_add, two.bytes (0 + 8 * i + j) (by omega)]
      exact (by decide : ∀ i, (h : i < 2) → ∀ j < 8, some ((0x90000000000000007#128).extractLsb' (8 * (0 + 8 * i + j)) 8) = some ((#v[7#64, 9#64])[i].extractLsb' (8 * j) 8)) i hi2 j hj8
    · intro i hi; simp [Ranges.has]

theorem handed_ : handedAt header places (header.seen start) held = [(0x100000000#64, 16)] := by
  refine (handed_same (show arg 64 start 0 ≠ 0#64 by rw [address]; decide)).trans ?_
  show [(arg 64 start 0, 16)] = _
  rw [address]
theorem list_ : header.handed (handedAt header places (header.seen start) held) = [(0x100000000#64, 16)] := handed_
theorem areas_ : header.allAreas 0 start () 4624 held = [⟨true, 7664#64, 4624⟩, ⟨false, 0x100000000#64, 16⟩] := by
  show [(⟨true, below start 4624, 4624⟩ : Area), ⟨false, arg 64 start 0, 16⟩] = _
  rw [address]; rfl
theorem apart : Versions.Apart 7664#64 4624 0x100000000#64 16 := by
  intro i hi
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega
theorem apart_ : ApartAll [] (header.allAreas 0 start () 4624 held ++ []) := by
  rw [areas_]
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact .inr (.inl apart)

theorem onlyThese : OnlyThese accessPlan [code] := by
  intro p x h
  change (if _ then some _ else none) = some x at h
  split at h
  · rename_i hc
    exact ⟨code, List.mem_cons_self .., _, hc.1, hc.2⟩
  · cases h

/-- Two places that share no byte. -/
theorem beside {a b n k : Nat} {q : BitVec 64} (hit : Claim.bytes (BitVec.ofNat 64 a) n q) (sa : a + n < 2^64) (sb : b + k < 2^64) (out : a + n ≤ b ∨ b + k ≤ a) : ¬ Claim.bytes (BitVec.ofNat 64 b) k q := by
  obtain ⟨i, hi, rfl⟩ := hit
  rintro ⟨j, hj, e⟩
  have e := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
  omega

theorem starts_ : own.Starts [(0x100000000#64, 16)] := by
  intro q
  change (pool q ∨ Claim.bytes 0x100000000#64 16 q) ↔ pool q ∨ ∃ b ∈ [(0x100000000#64, 16)], own.Block [] b.1 q
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨_, List.mem_cons_self .., 16, ⟨rfl, rfl⟩, h⟩
  · rintro (h | ⟨b, _, m, ⟨h1, h2⟩, hb⟩)
    · exact .inl h
    · rw [h1, h2] at hb; exact .inr hb
theorem away_ : AwayOr own 4624 start [(0x100000000#64, 16)] (header.allAreas 0 start () 4624 held) := by
  have stk : ∀ q, Claim.bytes 7664#64 4624 q → ¬ own.whole q := by
    rintro q hit ((h | h) | h)
    · exact beside (a := 7664) (b := 0x1000) hit (by decide) (by decide) (by decide) h
    · exact beside (a := 7664) (b := 0x1100) hit (by decide) (by decide) (by decide) h
    · exact beside (a := 7664) (b := 0x100000000) hit (by decide) (by decide) (by decide) h
  refine ⟨?_, ?_⟩
  · intro a ma q hit
    cases List.mem_singleton.mp ma
    exact stk q hit
  · rw [areas_]
    intro a ma
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl
    · exact .inl stk
    · exact .inr ⟨(0x100000000#64, 16), List.mem_cons_self .., fun _ h => h⟩
theorem errno_ : ∀ i < 4, own.bytes [] (own.errno + BitVec.ofNat 64 i) := fun i hi => .inl ⟨i, hi, rfl⟩
theorem heap_ : HeapGiven own machine [(0x100000000#64, 16)] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by decide, fun q hq => ⟨q, .inr hq, rfl⟩⟩
  · rintro p m ⟨rfl, rfl⟩; exact ⟨by decide, by decide⟩
  · rintro p m k ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro p m ⟨rfl, rfl⟩ q hit (h | h)
    · exact beside (a := 0x100000000) (b := 0x1000) hit (by decide) (by decide) (by decide) h
    · exact beside (a := 0x100000000) (b := 0x1100) hit (by decide) (by decide) (by decide) h
  · rintro p m p' k ⟨rfl, _⟩ ⟨rfl, _⟩ ne; exact absurd rfl ne
  · intro b mb
    obtain rfl := List.mem_singleton.mp mb
    exact ⟨by decide, 16, Nat.le_refl _, by decide, rfl, rfl⟩
theorem clear_code : (0 + BitVec.ofNat 64 0x100083f0 : BitVec 64) ≠ home ∧ ∀ c ∈ header.allAreas 0 start () 4624 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0 + BitVec.ofNat 64 0x100083f0 + BitVec.ofNat 64 i) := by
  refine ⟨by decide, ?_⟩
  rw [areas_]
  intro c mc i hi
  have hit : Claim.bytes (BitVec.ofNat 64 0x100083f0) 4 (0 + BitVec.ofNat 64 0x100083f0 + BitVec.ofNat 64 i) := ⟨i, hi, congrArg (· + BitVec.ofNat 64 i) (BitVec.zero_add _)⟩
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
  rcases mc with rfl | rfl
  · exact beside (b := 7664) hit (by decide) (by decide) (by decide)
  · exact beside (b := 0x100000000) hit (by decide) (by decide) (by decide)

theorem example_ : Example header .fixed true none none ((), ()) (fun _ _ => True) (fun _ _ => 4624) 4624 value (handedAt header places) := by
  refine ⟨0, accessPlan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], .returns ⟨0#64, (), nothing, []⟩, fun _ => rfl, .inl rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, ?_, trivial, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, ?_, ?_, ?_, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a ma _
    obtain rfl := List.mem_singleton.mp ma
    exact ⟨called, clear_code⟩
  · exact ⟨nofun, nofun, trivial, trivial, nofun, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · exact apart_
  · show ApartAll (oneRoot header.blocks header.arrays) [(⟨true, below start 4624, 4624⟩ : Area), ⟨true, arg 64 start 0, 16⟩]
    rw [address]
    intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact .inr (.inl apart)
  · intro _
    refine ⟨nofun, ?_⟩
    rw [list_]; exact starts_
  · intro _
    rw [list_]; exact ⟨away_, errno_⟩
  · intro _
    rw [list_]; exact ⟨heap_, onlyThese⟩
  · intro _
    have data : header.argumentAreas start held = [⟨false, 0x100000000#64, 16⟩] := by
      show [(⟨false, arg 64 start 0, 16⟩ : Area)] = _
      rw [address]
    refine ⟨by rw [data]; simp, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩
    · show ∀ a ∈ [(⟨false, arg 64 start 0, 16⟩ : Area)], 2^32 ≤ a.start.toNat
      rw [address]; simp
    · show 16 + 0 < 2^32
      decide
    · trivial
end OpenDoor.more_array.Example

namespace OpenDoor.more_array
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000

/-- The certificate for the whole function. CONDITIONAL on `reallocarray`. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] (fun _ _ => True) (fun _ _ => 4624) 4624 none (fun _ => value) (handedAt header places) where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      obtain rfl := List.mem_singleton.mp ma
      cases e
      intro f mf
      obtain rfl := List.mem_singleton.mp mf
      decide +kernel
    · intro a ma d md
      obtain rfl := List.mem_singleton.mp ma
      simp only [Assumption.everywhere, reallocarray, List.append_nil, List.mem_singleton] at md
      subst md
      exact ⟨code, List.mem_cons_self .., 4, by decide, by decide +kernel⟩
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

/-- One ordinary call meets every condition. That the assumption on `reallocarray` is true in it is not shown. -/
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .fixed true none none ((), ()) (fun _ _ => True) (fun _ _ => 4624) 4624 value (handedAt header places) := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] (fun _ _ => True) (fun _ _ => 4624) 4624 none (fun _ => value) (handedAt header places) := result
end OpenDoor.more_array

/-! ## `reallocarray` can move this block
The certificate would hold, too, if `reallocarray` always answered NULL. So here is one call in which `more_array` really comes to its call of `reallocarray` with the caller's block, and a new block of 64 bytes fits at 0x1100. -/
namespace OpenDoor.more_array.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open Steps.more_array
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem ready : header.Ready (fun _ _ => True) (fun _ _ => 4624) (header.handed (handedAt header places (header.seen start) held)) 0 accessPlan machine start own () held .fixed := by
  rw [list_]
  refine ⟨⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel, nofun, nofun, nofun, ?_, ?_, ?_, trivial,
    by rw [sp]; decide, fun _ => stack, apart_, starts_, away_, errno_, heap_, onlyThese, nofun, by unfold Header.Distinct; decide⟩
  · intro a ma _
    obtain rfl := List.mem_singleton.mp ma
    exact ⟨called, nofun⟩
  · intro a ma _
    obtain rfl := List.mem_singleton.mp ma
    exact clear_code
  · exact ⟨nofun, nofun, trivial, trivial, nofun, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- The place for the new block: 64 bytes at 0x1100, there from the start. -/
theorem available : Usable start 0x1100#64 64 := by
  have all : ReadOK start (memory start) 0x1100#64 64 0#512 :=
    Platform.Linked.readElement (d := args) mapping 0x10000830#64 0x1100 64 0#512 rfl (by decide +kernel) (by decide +kernel)
  have b := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000830#64 writable 4352 7936 (by decide) (by decide) (by decide +kernel) rfl
  exact ⟨⟨⟨by decide, fun i hi => all.normal i hi⟩, fun i hi => (congrArg Option.isSome (all.bytes i hi)).trans rfl⟩, fun i hi => b.byte i (by omega)⟩

/-- The call itself: `v` is the first state in `reallocarray`. -/
theorem comes : ∃ v, header.ComesTo ((), ()) 0 machine start own 0 reallocarray () .call [] v ∧ arg 64 v 0 = 0x100000000#64 ∧ arg 64 v 1 = 8#64 ∧ arg 64 v 2 = 8#64 ∧
    Fitting machine (fun q => own.bytes [] q ∨ own.Block [] (arg 64 v 0) q) own.errno v 0x1100#64 64 := by
  have grant : ByteBudget machine start (frameBase start) 16 := Library.StackGiven.frame (room := 4608) stack (by decide) (by decide)
  have starts' : own.Starts (blocks start held) := by rw [show blocks start held = [(0x100000000#64, 16)] from (handed_same (by show arg 64 start 0 ≠ 0#64; rw [address]; decide)).symm.trans handed_]; exact starts_
  have heap' : HeapGiven own machine (blocks start held) := by rw [show blocks start held = [(0x100000000#64, 16)] from (handed_same (by show arg 64 start 0 ≠ 0#64; rw [address]; decide)).symm.trans handed_]; exact heap_
  have clear : Clear own start := fun q hit => away_.1 _ List.mem_cons_self q hit
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 start)
  obtain ⟨u, _, here, snap, log⟩ := path0.body (img := image) (loaded fn_code) safe ready.det start (touch start held []) (initial start)
    (stack_scope clear (heap'.accounted starts') [] a0.1) (FrameSlots.aligned grant 1 (by decide) (FrameSlots.top _ 16)) a0.2 start ready.here (startSnap start)
  have row := Library.Site.of (library := [0x100083f0]) (target := 0x100083f0) (i := 4) (room := 4608) (F := 16) (loaded fn_code) safe (by decide +kernel) called List.mem_cons_self stack (stack_at start) (by decide) (by decide) (by decide)
  obtain ⟨v, ent⟩ := Return.enter (t := entryOut start) (scope := fun _ => False) safe ready.det row.row ⟨(Run.refl machine u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry machine 0x100083f0 (site image 4) start (entryOut start) v := .ofEntered (u := u) (scope := fun _ => False) (plan := accessPlan)
    ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = site image 4 + 4#64 := by rw [ent.snap.2.1, Return.link_lr]; rfl
  have go : Library.Calls machine 0x100083f0 u v := ⟨ent.run, ent.cursor, by rw [link, here.1]⟩
  have owed : Owed machine start (.at_ 0x100083f0) .call 0x100083f0 4608 v := by
    refine ⟨ent.cursor, ?_, ?_, ?_⟩
    · show ∃ x, machine.code v.regs.gpr[30] x
      rw [link]; exact row.resume
    · rw [ev.regs.sp]; exact (StaysFor.ofWalks (P := fun _ => True) ev.snap.1).budget row.stack (fun _ _ => trivial)
    · rw [ev.regs.sp]; exact row.level
  have x0 : arg 64 v 0 = 0x100000000#64 := ((ev.regs.regs 0 (by decide) (by decide)).trans (entry_regs start).1).trans address
  have x1 : arg 64 v 1 = 8#64 := (ev.regs.regs 1 (by decide) (by decide)).trans (entry_regs start).2.1
  have x2 : arg 64 v 2 = 8#64 := (ev.regs.regs 2 (by decide) (by decide)).trans (entry_regs start).2.2.1
  have here' : At machine (0 + BitVec.ofNat 64 0x10000840) u := (show site image 4 = 0 + BitVec.ofNat 64 0x10000840 by decide +kernel) ▸ here
  have ours : own.Ours [] 0x100000000#64 := ⟨16, ⟨rfl, rfl⟩, fun _ h => .inr h⟩
  have lib : ∀ q, Claim.bytes 0x1100#64 64 q → own.bytes [] q := fun q h => .inr h
  refine ⟨v, ⟨.here, by show (0 + BitVec.ofNat 64 0x100083f0 : BitVec 64) ≠ 0#64; decide, ⟨0x10000840, List.mem_cons_self .., u, (noFar onlyThese).passed .start log, here', go, StaysFor.ofWalks ev.snap.1⟩, owed,
    ⟨trivial, ⟨by show (arg 64 v 1).toNat * (arg 64 v 2).toNat ≠ 0; rw [x1, x2]; decide, by rw [x0]; exact .inr ours⟩⟩⟩, x0, x1, x2, ?_⟩
  refine ⟨by decide, by decide, ?_, fun q h => .inl (lib q h), ?_, Walks.usable ev.snap.1 available fun i hi => ?_, fun q h => ready.heap.reach q (.inl (lib q h))⟩
  · intro a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  · exact fun q h => beside (a := 0x1100) (b := 0x1000) h (by decide) (by decide) (by decide)
  · have wh : own.whole (0x1100#64 + BitVec.ofNat 64 i) := .inl (lib _ ⟨i, hi, rfl⟩)
    exact (congrArg Option.isSome ((ev.snap.2.2.2.2 _ (Library.untagged_at available.read.low hi)).trans (entry_same fun stk => clear _ stk wh))).trans (available.read.present i hi)

/-- `more_array` comes to its call of `reallocarray` with the block at 2^32, which is not NULL, and a new block of 64 bytes fits. -/
theorem moves_reallocarray : ∃ _ : Unit, header.ExampleMoves 0 ((), ()) (fun _ _ => True) (fun _ _ => 4624) (handedAt header places) .fixed := by
  obtain ⟨v, came, x0, x1, x2, fit⟩ := comes
  have n : (Size.times 1 2).of v = 64 := by show (arg 64 v 1).toNat * (arg 64 v 2).toNat = 64; rw [x1, x2]; rfl
  exact ⟨(), 0, accessPlan, machine, start, own, (), held, ready, reallocarray, (), .call, [], v, 0, .times 1 2, .c, 0x1100#64, came, trivial, rfl, by rw [x0]; decide, by rw [n]; exact fit⟩
end OpenDoor.more_array.Example
end
