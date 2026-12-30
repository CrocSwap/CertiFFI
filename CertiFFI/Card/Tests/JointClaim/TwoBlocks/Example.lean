/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.TwoBlocks.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
/-! One call, `two(32)`, in which all conditions hold together: the stack below 0x3000, the library's own memory at 0x1000 (`errno`) and 64 bytes at 0x1100. For this call the model allows both ends: with two blocks from `malloc` it returns, and if the second call answers NULL it leaves, and the first block is still given out. -/
noncomputable section
namespace CertiFFI.Card.Tests.JointClaim.TwoBlocks.Example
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
/-- The function, `ret` at `malloc` and at `free`, and the first instruction of `stop`. -/
def page (i : Nat) : BitVec 8 :=
  if 0x10000000 ≤ i ∧ i < 0x10000040 then wordByte words_ (i - 0x10000000) else
  if 0x10000040 ≤ i ∧ i < 0x10000044 then wordByte [0xd65f03c0#32] (i - 0x10000040) else
  if 0x10000060 ≤ i ∧ i < 0x10000064 then wordByte [0x14000000#32] (i - 0x10000060) else
  if 0x10000070 ≤ i ∧ i < 0x10000074 then wordByte [0xd65f03c0#32] (i - 0x10000070) else 0#8
def sites : List Nat := (List.range 16).map (0x10000000 + 4 * ·) ++ [0x10000040, 0x10000060, 0x10000070]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1, 2]
def pool (q : BitVec 64) := Claim.bytes 0x1000#64 4 q ∨ Claim.bytes 0x1100#64 64 q
def own : Own := ⟨fun _ => pool, 0x1000, fun _ _ _ => False, pool, fun _ _ _ _ => False⟩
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
    have hi_bounds : 0x10000000 ≤ i ∧ i < 0x10000074 := by
      have ok : (sites.all fun k => decide (0x10000000 ≤ k ∧ k < 0x10000074)) = true := by decide +kernel
      have ok' : ∀ k ∈ sites, 0x10000000 ≤ k ∧ k < 0x10000074 := by simpa only [List.all_eq_true, decide_eq_true_eq] using ok
      exact ok' i hi
    have hpx : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat < 2^56 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hy with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega

abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 32).setIfInBounds 30 home, 0x3000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10000000#64
theorem sp : start.regs.SP_EL0 = 0x3000#64 := rfl
theorem asks : arg 64 start 0 = 32#64 := show start.regs.gpr[0] = 32#64 by decide +kernel
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc code.text i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem called (i : Nat) (h : i ∈ sites) : ∃ w, machine.code (0 + BitVec.ofNat 64 i) w := ⟨_, i, h, BitVec.zero_add _, rfl⟩
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x10000000) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000000 by decide +kernel) ▸ h
theorem stack : StackGiven 4640 machine start := by
  have b0 := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000000#64 writable 7648 4640 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨b0.alignBot, b0.alignBits, b0.normal, b0.w16, b0.low, ?_⟩, b0.byte⟩, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  intro q hq
  obtain ⟨y, hy, htag⟩ := b0.inW q hq
  exact ⟨y, .inl hy, htag⟩
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩
theorem areas_ : header.allAreas 0 start () 4640 held = [⟨true, 7648#64, 4640⟩] := rfl
theorem onlyThese : OnlyThese accessPlan [code] := by
  intro p x h
  change (if _ then some _ else none) = some x at h
  split at h
  · rename_i hc
    exact ⟨code, List.mem_cons_self .., _, hc.1, hc.2⟩
  · cases h
theorem away : AwayFrom own (header.allAreas 0 start () 4640 held) := by
  rw [areas_]
  intro a ma q ⟨j, hj, e⟩ h
  obtain rfl := List.mem_singleton.mp ma
  rcases h with ⟨i, hi, e2⟩ | ⟨i, hi, e2⟩ <;>
    have eq := congrArg BitVec.toNat (e.symm.trans e2) <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega
theorem clear_malloc : ∀ c ∈ header.allAreas 0 start () 4640 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0 + BitVec.ofNat 64 0x10000040 + BitVec.ofNat 64 i) := by
  rw [areas_]
  intro c mc i hi ⟨j, hj, e⟩
  have e := congrArg BitVec.toNat e
  obtain rfl := List.mem_singleton.mp mc
  have zero : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, zero] at e hj
  omega
theorem clear_free : ∀ c ∈ header.allAreas 0 start () 4640 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0 + BitVec.ofNat 64 0x10000070 + BitVec.ofNat 64 i) := by
  rw [areas_]
  intro c mc i hi ⟨j, hj, e⟩
  have e := congrArg BitVec.toNat e
  obtain rfl := List.mem_singleton.mp mc
  have zero : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, zero] at e hj
  omega
theorem exits_ : ∀ e ∈ header.exits, ∃ w, machine.code (e.start 0) w := by
  intro e me
  obtain rfl := List.mem_singleton.mp me
  exact called 0x10000060 (by decide +kernel)
theorem given_ : header.given 0 machine start own () held := ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem heap : HeapGiven own machine [] :=
  ⟨⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩, nofun, List.nodup_nil, fun q hq => ⟨q, .inr hq, rfl⟩⟩
theorem alone (x : Area) : ApartAll [] [x] := by
  intro i j hi hj lt
  have hj1 : j < 1 := hj
  omega

/-- The first call of `malloc` answers with the block at 0x1100, the second one with `x0`. -/
def replies (x0 : BitVec 64) : List Reply := [⟨0, 0x1100, 0, 0, none, .none, []⟩, ⟨0, x0, 0, 0, none, .none, []⟩]
/-- `ends`: which end the model allows after these two answers. -/
theorem witness (full : Bool) (ends : Option (Fin header.exits.length)) (x0 : BitVec 64) (h : (answer 32 (replies x0)).Is ends) :
    Joint.Example header .fixed full none ends ((), (), ()) (fun _ _ => True) (fun _ _ => 4640) 4640 (exactly value) := by
  refine ⟨0, accessPlan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨replies x0, answer 32 (replies x0), nofun, ?_, h⟩, nofun, nofun, exits_, ⟨nofun, nofun, trivial⟩, nofun, ?_, given_, trivial, by rw [sp]; decide, fun _ => stack, rfl, alone _, nofun, nofun, alone _,
    fun _ => ⟨nofun, fun _ => Iff.rfl⟩, fun _ => ⟨away, fun i hi => .inl ⟨i, hi, rfl⟩⟩, fun _ => ⟨heap, onlyThese⟩, fun _ => ⟨nofun, ⟨nofun, show 0 < 2 ^ 32 by decide, trivial⟩, trivial, trivial, nofun⟩, nofun, by unfold Header.Distinct; decide⟩
  · show answer 32 _ = answer ((header.seen start _).x 0) _
    exact congrArg (answer · _) (show arg 64 start 0 = 32#64 from asks).symm
  · intro a ma _
    rcases List.mem_cons.mp ma with rfl | ma
    · exact ⟨called 0x10000040 (by decide +kernel), show (0 + BitVec.ofNat 64 0x10000040 : BitVec 64) ≠ home by decide, clear_malloc⟩
    · obtain rfl := List.mem_singleton.mp ma
      exact ⟨called 0x10000070 (by decide +kernel), show (0 + BitVec.ofNat 64 0x10000070 : BitVec 64) ≠ home by decide, clear_free⟩
theorem block : (answer 32 (replies 0x1120)).Is none := by
  rw [show answer 32 (replies 0x1120) = .returns _ from ite_eq_right (by decide)]; trivial
theorem null : (answer 32 (replies 0)).Is (some ⟨0, Nat.zero_lt_one⟩) := by
  rw [show answer 32 (replies 0) = .leaves ⟨0, Nat.zero_lt_one⟩ () nothing [blank 0x1100 32] [] from ite_eq_left rfl]; rfl
theorem ready : header.Ready (fun _ _ => True) (fun _ _ => 4640) [] 0 accessPlan machine start own () held .fixed := by
  refine ⟨⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel, nofun, nofun, exits_, ?_, ?_, given_, trivial, by rw [sp]; decide, fun _ => stack, alone _, fun _ => Iff.rfl, away,
    fun i hi => .inl ⟨i, hi, rfl⟩, heap, onlyThese, nofun, by unfold Header.Distinct; decide⟩
  · intro a ma _
    rcases List.mem_cons.mp ma with rfl | ma
    · exact ⟨called 0x10000040 (by decide +kernel), nofun⟩
    · obtain rfl := List.mem_singleton.mp ma
      exact ⟨called 0x10000070 (by decide +kernel), nofun⟩
  · intro a ma _
    rcases List.mem_cons.mp ma with rfl | ma
    · exact ⟨show (0 + BitVec.ofNat 64 0x10000040 : BitVec 64) ≠ home by decide, clear_malloc⟩
    · obtain rfl := List.mem_singleton.mp ma
      exact ⟨show (0 + BitVec.ofNat 64 0x10000070 : BitVec 64) ≠ home by decide, clear_free⟩

/-- 32 bytes at 0x1100 are there for reading and writing. -/
theorem available : Usable start 0x1100#64 32 := by
  have rd : ReadOK start (memory start) 0x1100#64 32 0 := Platform.Linked.readElement (d := args) mapping 0x10000000#64 4352 32 0 rfl (by decide +kernel) (by decide +kernel)
  have b := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000000#64 writable 4352 7936 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨rd.low, rd.normal⟩, ?_⟩, fun i hi => b.byte i (by omega)⟩
  intro i hi
  change (memory start (0x1100#64 + BitVec.ofNat 64 i)).isSome = true
  rw [rd.bytes i hi]
  rfl
theorem fits {v : State} (walk : Walks (seeReset start) (seeReset v)) (same : ∀ i < 32, memory v (0x1100#64 + BitVec.ofNat 64 i) = memory start (0x1100#64 + BitVec.ofNat 64 i)) :
    Fitting machine (own.bytes []) own.errno v 0x1100#64 32 := by
  have incl : ∀ q, Claim.bytes 0x1100#64 32 q → own.bytes [] q := by
    rintro q ⟨i, hi, rfl⟩
    exact .inr ⟨i, by omega, rfl⟩
  refine ⟨by decide, by decide, ?_, incl, ?_, Walks.usable walk available ?_, fun q h => ready.heap.reach q (incl q h)⟩
  · intro a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  · change ∀ q, Claim.bytes 0x1100#64 32 q → ¬ Claim.bytes 0x1000#64 4 q
    rintro q ⟨i, hi, e⟩ ⟨j, hj, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    omega
  · intro i hi
    rw [same i hi]
    exact available.read.present i hi

/-- The function comes to its first call of `malloc` and asks for 32 bytes, and they fit at 0x1100. -/
theorem reaches : ∃ v, header.ComesTo ((), (), ()) 0 machine start own 0 malloc () .call [] v ∧ arg 64 v 0 = 32#64 ∧ Fitting machine (own.bytes []) own.errno v 0x1100#64 32 := by
  have laid : Steps.two.Loaded image accessPlan machine := loaded fn_code
  have st : StackGiven (32 + 4608) machine start := stack
  have grant := Library.StackGiven.frame st (by decide) (by decide)
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 start)
  have acc2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (loc2 start)
  obtain ⟨u, _, here, snap, log⟩ := Steps.two.path0.body (img := image) laid safe ready.det start (touch start held []) (initial start) (stack_scope [] acc0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) acc0.2 (stack_scope [] acc2.1) (FrameSlots.aligned grant 0 (by decide) (loc0 start)) acc2.2 start ready.here (startSnap start)
  obtain ⟨a, a0⟩ := begun (own := own) start
  have row := Library.Site.of (library := targets) (target := 0x10000040#64) (i := 4) (room := 4608) (F := 32) laid safe (by decide +kernel) (called 0x10000040 (by decide +kernel)) (by decide) stack (a.sp.trans (BitVec.add_zero _)) (by decide) (by decide) (by decide)
  obtain ⟨v, ent⟩ := Return.enter (t := Steps.two.path0.out image (initial start)) (scope := fun _ => False) safe ready.det row.row ⟨(Run.refl machine u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry machine 0x10000040#64 (at' 4) start (Steps.two.path0.out image (initial start)) v := .ofEntered (u := u) (scope := fun _ => False) (plan := accessPlan) ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = at' 4 + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have owed : Owed machine start (.at_ 0x10000040) .call 0x10000040#64 4608 v := by
    refine ⟨ent.cursor, ?_, ?_, ?_⟩
    · show ∃ x, machine.code v.regs.gpr[30] x
      rw [link]
      exact row.resume
    · rw [ev.regs.sp]
      exact (StaysFor.ofWalks (P := fun _ => True) ev.snap.1).budget row.stack (fun _ _ => trivial)
    · rw [ev.regs.sp]
      exact row.level
  have want : arg 64 v 0 = 32#64 := (ev.regs.regs 0 (by decide) (by decide)).trans (a0.trans asks)
  refine ⟨v, ⟨.here, show (0x10000040#64 : BitVec 64) ≠ 0#64 by decide, ⟨0x10000010, by decide, u, (noFar onlyThese).passed .start log, ?_, ⟨ent.run, ent.cursor, by rw [link, here.1]⟩, StaysFor.ofWalks ev.snap.1⟩, owed, ⟨trivial, trivial⟩⟩, want, fits ev.snap.1 ?_⟩
  · exact (show Steps.two.site image 4 = 0 + BitVec.ofNat 64 0x10000010 by decide +kernel) ▸ here
  · intro i hi
    refine (ev.snap.2.2.2.2 _ (Library.untagged_at available.read.low hi)).trans ?_
    exact Library.outside_frame (room := 4608) (F := 32) (s := start) (framed start) _ (fun hit => away _ List.mem_cons_self _ hit (.inr ⟨i, by omega, rfl⟩))
theorem gives : header.ExampleGives 0 ((), (), ()) (fun _ _ => True) (fun _ _ => 4640) (fun _ _ => []) .fixed := by
  obtain ⟨v, came, want, fit⟩ := reaches
  refine ⟨0, accessPlan, machine, start, own, (), held, ready, malloc, (), .call, [], v, .reg 0, .c, 0x1100#64, came, nofun, rfl, ?_⟩
  change Fitting machine (own.bytes []) own.errno v 0x1100#64 (arg 64 v 0).toNat .c
  rw [want]
  exact fit
end CertiFFI.Card.Tests.JointClaim.TwoBlocks.Example

namespace CertiFFI.Card.Tests.JointClaim.TwoBlocks
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged TagEq)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The whole certificate. CONDITIONAL on `malloc` and `free`. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), (), ())) [] [] (fun _ _ => True) (fun _ _ => 4640) 4640 none (fun _ => exactly value) where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      rcases List.mem_cons.mp ma with rfl | ma
      · cases e
        intro f mf
        cases List.mem_singleton.mp mf
        decide +kernel
      · obtain rfl := List.mem_singleton.mp ma
        cases e
        intro f mf
        cases List.mem_singleton.mp mf
        decide +kernel
    · intro a ma d md
      rcases List.mem_cons.mp ma with rfl | ma
      · simp only [Assumption.everywhere, malloc, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at md
        rcases md with rfl | rfl
        · exact ⟨code, List.mem_cons_self .., 4, by decide, by decide +kernel⟩
        · exact ⟨code, List.mem_cons_self .., 8, by decide, by decide +kernel⟩
      · obtain rfl := List.mem_singleton.mp ma
        simp only [Assumption.everywhere, free, List.append_nil, List.mem_singleton] at md
        subst md
        exact ⟨code, List.mem_cons_self .., 10, by decide, by decide +kernel⟩
  aligned := by show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true; decide +kernel
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.witness true none 0x1120 Example.block⟩
  leaves i := ⟨(), Example.witness false (some i) 0 (by rw [show i = ⟨0, Nat.zero_lt_one⟩ from @Subsingleton.elim (Fin 1) _ _ _]; exact Example.null)⟩
  pointers k a h p := by
    match k, h with
    | 0, h => cases h; cases p
    | 1, h => cases h; cases p
    | k + 2, h => cases h
  works _ := works
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .fixed true none none ((), (), ()) (fun _ _ => True) (fun _ _ => 4640) 4640 (exactly value) := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), (), ())) [] [] (fun _ _ => True) (fun _ _ => 4640) 4640 none (fun _ => exactly value) := result
/-- `two(32)`: the function comes to its call of `malloc`, and a new block of this size fits. -/
theorem Example.gives_malloc : ∃ _ : Unit, header.ExampleGives 0 ((), (), ()) (fun _ _ => True) (fun _ _ => 4640) (fun _ _ => []) .fixed := ⟨(), Example.gives⟩
end CertiFFI.Card.Tests.JointClaim.TwoBlocks
end
