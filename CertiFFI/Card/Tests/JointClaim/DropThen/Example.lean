/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.DropThen.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call with old at 0x1100, next at twice, x = 20 and sp = 0x3000. -/
noncomputable section
namespace CertiFFI.Card.Tests.DropThen.Example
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
def wordsOf (t : Listing.Text) : List (BitVec 32) := (List.range t.count).map t.words
def page (i : Nat) : BitVec 8 :=
  if 0x100000f0 ≤ i ∧ i < 0x100000f8 then wordByte (wordsOf CertiFFI.Card.Tests.DropThen.Twice.listing) (i - 0x100000f0) else
  if 0x10000100 ≤ i ∧ i < 0x1000012c then wordByte (wordsOf listing) (i - 0x10000100) else
  if 0x100001d0 ≤ i ∧ i < 0x100001d4 then wordByte [0xd65f03c0#32] (i - 0x100001d0) else 0#8
/-- The two functions, and a `ret` at the assumed one. -/
def sites : List Nat := (List.range 11).map (0x10000100 + 4 * ·) ++ (List.range 2).map (0x100000f0 + 4 * ·) ++ [0x100001d0]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1, 2]


/-- The library owns errno. The caller hands in one live 64-byte block. -/
def pool (q : BitVec 64) := Claim.bytes 0x1000#64 4 q ∨ Claim.bytes 0x1100#64 64 q
def own : Own := { bytes := fun _ => Claim.bytes 0x1000#64 4, errno := 0x1000#64, given := fun _ p n => p = 0x1100#64 ∧ n = 64, comes := fun _ _ _ _ => False, whole := pool }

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
    have hi_bounds : 0x100000f0 ≤ i ∧ i < 0x100001d4 := by
      have ok : (sites.all fun k => decide (0x100000f0 ≤ k ∧ k < 0x100001d4)) = true := by decide +kernel
      have ok' : ∀ k ∈ sites, 0x100000f0 ≤ k ∧ k < 0x100001d4 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using ok
      exact ok' i hi
    have hpx : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat < 2^56 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hy with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega

abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x1100).setIfInBounds 1 0x100000f0).setIfInBounds 2 20).setIfInBounds 30 home, 0x3000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10000100#64
theorem sp : start.regs.SP_EL0 = 0x3000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc code.text i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem twice_code : ∀ i < CertiFFI.Card.Tests.DropThen.Twice.listing.count, machine.code (Layout.pc CertiFFI.Card.Tests.DropThen.Twice.code.pc CertiFFI.Card.Tests.DropThen.Twice.code.text i) (CertiFFI.Card.Tests.DropThen.Twice.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc CertiFFI.Card.Tests.DropThen.Twice.code.pc CertiFFI.Card.Tests.DropThen.Twice.code.text) (words := CertiFFI.Card.Tests.DropThen.Twice.listing.words) (count := CertiFFI.Card.Tests.DropThen.Twice.listing.count) (ret := home) (by decide +kernel)
/-- Two codes: which one a text is, is read off its number of instructions. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 11 then code.pc else CertiFFI.Card.Tests.DropThen.Twice.code.pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 11 then code.width else CertiFFI.Card.Tests.DropThen.Twice.code.width
abbrev texts : List Listing.Text := [listing, CertiFFI.Card.Tests.DropThen.Twice.listing]
def plan : AccessPlan := Layout.plan place widths texts
theorem fits_ : Layout.fits place texts = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code 0 :: header.reaches 0) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := texts) (t := listing) fits_ (List.Mem.head _) fn_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := texts) (t := CertiFFI.Card.Tests.DropThen.Twice.listing) fits_ (List.Mem.tail _ (List.Mem.head _)) twice_code (by decide +kernel)⟩
theorem called : ∃ w, machine.code (0 + BitVec.ofNat 64 0x100001d0) w := ⟨_, 0x100001d0, by decide +kernel, BitVec.zero_add _, rfl⟩
theorem entered_ : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x10000100) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000100 by decide +kernel) ▸ h

theorem stack : StackGiven 4640 machine start := by
  have b0 := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000100#64 writable 7648 4640 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨b0.alignBot, b0.alignBits, b0.normal, b0.w16, b0.low, ?_⟩, b0.byte⟩, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  intro q hq
  obtain ⟨y, hy, htag⟩ := b0.inW q hq
  exact ⟨y, .inl hy, htag⟩

def held : header.Held := ⟨(), (), (), (), (), (), ()⟩
theorem areas_ : header.allAreas 0 start () 4640 held = [⟨true, 7648#64, 4640⟩] := rfl

theorem onlyThese : OnlyThese plan (header.code 0 :: header.reaches 0) := by
  intro p x h
  change (if _ then some _ else if _ then some _ else none) = some x at h
  split at h
  · rename_i hc
    exact ⟨code, List.mem_cons_self .., _, hc.1, hc.2⟩
  split at h
  · rename_i hc
    exact ⟨CertiFFI.Card.Tests.DropThen.Twice.code, List.mem_cons_of_mem _ (List.mem_cons_self ..), _, hc.1, hc.2⟩
  · cases h

theorem away : AwayFrom own (header.allAreas 0 start () 4640 held) := by
  rw [areas_]
  intro a ma q ⟨j, hj, e⟩ h
  obtain rfl := List.mem_singleton.mp ma
  rcases h with ⟨i, hi, e2⟩ | ⟨i, hi, e2⟩ <;>
    have eq := congrArg BitVec.toNat (e.symm.trans e2) <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega

theorem clear_code : (0 + BitVec.ofNat 64 0x100001d0 : BitVec 64) ≠ home ∧ ∀ c ∈ header.allAreas 0 start () 4640 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0 + BitVec.ofNat 64 0x100001d0 + BitVec.ofNat 64 i) := by
  refine ⟨by decide, ?_⟩
  rw [show (0 + BitVec.ofNat 64 0x100001d0 : BitVec 64) = 0x100001d0#64 by decide, areas_]
  intro c mc i hi ⟨j, hj, e⟩
  obtain rfl := List.mem_singleton.mp mc
  have e := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj
  omega


theorem open_page : UserView.el0FetchGuarded? (seeReset start) (0 + BitVec.ofNat 64 0x100000f0) = some false := by
  have h := (Platform.Linked.Mapping.byteOfRange (show mapping.rangeOK 0x100000f0 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) 0x10000100#64
  have same : (0 + BitVec.ofNat 64 0x100000f0 : BitVec 64) = BitVec.ofNat 64 (0x100000f0 + 0) := by decide
  rw [Platform.Linked.Mapping.reset (d := args)]
  exact (congrArg (UserView.el0FetchGuarded? _) same).trans h

abbrev givenBlock : List (BitVec 64 × Nat) := [(0x1100#64, 1)]
theorem starts : own.Starts givenBlock := by
  intro q
  constructor
  · rintro (h|h)
    · exact .inl h
    · exact .inr ⟨_, List.mem_cons_self, 64, ⟨rfl,rfl⟩, h⟩
  · rintro (h|⟨b,mb,n,gn,h⟩)
    · exact .inl h
    obtain rfl := List.mem_singleton.mp mb
    obtain rfl : n = 64 := gn.2
    exact .inr h

theorem heap_ : HeapGiven own machine givenBlock := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by decide, fun q hq => ⟨q, .inr hq, rfl⟩⟩
  · rintro p n ⟨rfl,rfl⟩
    decide
  · rintro p n k ⟨_,rfl⟩ ⟨_,rfl⟩
    rfl
  · rintro p n ⟨rfl,rfl⟩ q ⟨i,hi,e⟩ ⟨j,hj,f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    omega
  · rintro p n p' k ⟨rfl,_⟩ ⟨rfl,_⟩ ne
    exact absurd rfl ne
  · intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨by decide, 64, by decide, by decide, rfl, rfl⟩

def reply : Reply := ⟨0,0,0,0,none,.none,[]⟩
theorem example_ : Example header .fixed true none none ((), ())
    (header.HoldsMoved .fixed none (fun _ _ => True) (fun _ _ => 4640) (exactly value) (handedAt header places))
    (fun _ _ => 4640) 4640 (exactly value) (handedAt header places) := by
  refine ⟨0, plan, machine, start, own, (), held, ⟨by decide, by decide⟩, loaded, safe,
    Platform.Linked.det checked, entered_, by decide, by decide +kernel,
    ⟨[reply], _, nofun, rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, ?_,
    ?_, by rw [sp]; decide, fun _ => stack, rfl, ?_, fun _ => ⟨by decide +kernel, by decide +kernel⟩,
    nofun, ?_, ?_, ?_, ?_, ?_, ?_, by unfold Header.Distinct; decide⟩
  · intro a ma _
    obtain rfl := List.mem_singleton.mp ma
    exact ⟨called, clear_code⟩
  · exact ⟨nofun, fun p mem => by cases List.mem_singleton.mp mem; rfl, trivial, trivial, nofun,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · refine Header.HoldsMoved.intro trivial ?_
    intro b x m _ moved
    have eq := moved.registers 0 (by intro p mp; cases List.mem_singleton.mp mp; decide)
    exact ⟨trivial, rfl, by show blockAt 1 (some (x.x 0)) ++ [] = blockAt 1 (some ((header.seen start).x 0)) ++ []; rw [eq], [reply], _, nofun, rfl, trivial⟩
  · show ApartAll [] (header.allAreas 0 start () 4640 held ++ [])
    rw [areas_]
    intro i j hi hj lt
    have hj1 : j < 1 := hj
    omega
  · show ApartAll (oneRoot [] header.arrays) [(⟨true, below start 4640, 4640⟩ : Area)]
    intro i j hi hj lt
    have hj1 : j < 1 := hj
    omega
  · exact fun _ => ⟨nofun, starts⟩
  · exact fun _ => ⟨⟨away, fun a ma => .inl (away a ma)⟩, fun i hi => ⟨i, hi, rfl⟩⟩
  · exact fun _ => ⟨heap_, onlyThese⟩
  · exact fun _ => ⟨nofun, ⟨nofun, show 0 < 2 ^ 32 by decide, trivial⟩, trivial, trivial, nofun⟩
  · intro d mem
    cases List.mem_singleton.mp mem
    exact open_page

end CertiFFI.Card.Tests.DropThen.Example

namespace CertiFFI.Card.Tests.DropThen
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000

theorem result : Statement where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      obtain rfl := List.mem_singleton.mp ma
      cases e
      have away := (addresses 0 (by decide)).2.2
      rw [main_zero, twice_zero] at away
      exact away
    · intro a ma d md
      obtain rfl := List.mem_singleton.mp ma
      simp only [Assumption.everywhere, free, List.append_nil, List.mem_singleton] at md
      subst md
      refine ⟨code, List.mem_cons_self, 5, show 6 < 11 by decide, ?_⟩
      have at_ := (callPC 0).symm
      exact at_
  aligned := by
    show alignedBoth _ _ _ _ (header.code 0) (header.reaches 0) = true
    rfl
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
  works _ := CertiFFI.Card.Tests.DropThen.works 0 (by decide) rfl
/-- One ordinary call meets every condition. That the assumption on `free` is true in it is not shown. -/
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .fixed true none none ((), ()) (header.HoldsMoved .fixed none (fun _ _ => True) (fun _ _ => 4640) (exactly value) (handedAt header places))
    (fun _ _ => 4640) 4640 (exactly value) (handedAt header places) := result.returns
theorem Example.runs : Statement := result
end CertiFFI.Card.Tests.DropThen
end
