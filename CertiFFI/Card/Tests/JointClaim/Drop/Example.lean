/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Drop.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimOwnAll
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.ThroughRules
/-! One call of `drop` in which all premises hold together, and which really comes to `release` with a block that is given out: the struct at 2^32, the block of 16 bytes 32 bytes behind it, `errno` 32 bytes behind the block, then the stack. How `release` behaves in this call comes from `own_exists`: some memory of the allocator that begins like `begin_` goes on as the assumption says. And the whole certificate. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Tests.Drop.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The machine -/
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
/-- The code, one instruction at `release`, and `b->data` = 0x100000020. All other bytes are 0. -/
def page (i : Nat) : BitVec 8 :=
  if 0x80000560 ≤ i ∧ i < 0x8000056c then wordByte [0xf9400400, 0xaa0103f0, 0xd61f0200] (i - 0x80000560) else
  if 0x80030000 ≤ i ∧ i < 0x80030004 then wordByte [0xd65f03c0] (i - 0x80030000) else
  if i = 0x100000008 then 0x20#8 else if i = 0x10000000c then 1#8 else 0#8
def sites : List Nat := (List.range 3).map (0x80000560 + 4 * ·) ++ [0x80030000]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000]
abbrev home : BitVec 64 := 0x3000#64
abbrev base : BitVec 64 := 0x80000000#64
abbrev regs0 : Vector (BitVec 64) 31 := (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x80030000).setIfInBounds 30 home
abbrev args : SynCore.Input := ⟨page, regs0, 0x1000000a0, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args mapping 0x80000560#64
abbrev machine : Env := Platform.Linked.outputEnv page sites home 0x100000000 0xa0
theorem mapped : (Platform.Linked.valid mapping page sites home && mapping.outputPagesOK 0x100000000 0xa0) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites home = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 0x100000000 0xa0 = true := Platform.Linked.Mapping.output_of_pages (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 0x100000000 ≤ a) (high : a + n ≤ 0x100000000 + 0xa0) : mapping.rangeOK a n = true := range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 0x100000000 ∨ 0x100000000 + 0xa0 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem det : CodeDet machine.code := Platform.Linked.det checked
theorem loaded_ : Claim.Loaded (accessPlan base) machine [code base] :=
  CertiFFI.Card.Tests.Drop.loaded (by decide) (by decide) (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := 3) (ret := home) (by decide +kernel))
theorem only : OnlyThese (accessPlan base) [code base] := by
  intro p x e
  simp only [accessPlan, Layout.plan] at e
  split at e
  · next ok => exact ⟨_, List.mem_singleton_self _, _, ok.1, ok.2⟩
  · cases e
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000560 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 0x80000560) rfl checked (by decide +kernel)
theorem registers : first.regs.gpr = regs0 := rfl
theorem link : first.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = home from rfl]; simp only [registers]; exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : first.regs.SP_EL0 = 0x1000000a0#64 := rfl
theorem below_ : below first 64 = 0x100000060#64 := by rw [below, stackPointer]; decide
theorem room_ : StackGiven 64 machine first := by
  have all : ByteBudget machine first (first.regs.SP_EL0 - BitVec.ofNat 64 0xa0) 0xa0 :=
    Platform.Linked.byteBudget (d := args) 0x80000560#64 window 0x100000000 0xa0 (by decide) (by decide) (by decide +kernel) rfl
  have last := all.slice 6 64 (by decide)
  rw [stackPointer] at last
  exact ⟨by rw [below, stackPointer]; exact last, by rw [stackPointer]; decide, by rw [stackPointer]; decide, by rw [stackPointer]; decide⟩

/-! ## The struct -/
theorem bytes_ {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK first (memory first) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 0x80000560#64 a n x rfl ok eq
theorem readable {a n : Nat} (low : 0x100000000 ≤ a) (high : a + n ≤ 0x100000000 + 0xa0) : Access.ReadGrant first (BitVec.ofNat 64 a) n := by
  have h : ReadOK first (memory first) (BitVec.ofNat 64 a) n (Versions.pack (fun j => page (a + j)) n) := bytes_ (inside low high) (fun j => (Versions.pack_byte (fun j => page (a + j)) j.isLt).symm)
  exact ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem there : box.base first = BitVec.ofNat 64 0x100000000 := by
  show arg 64 first 0 = _; rw [arg_of first 0 (by decide)]; simp only [registers]; decide +kernel
theorem target : arg 64 first 1 = 0x80030000#64 := by rw [arg_of first 1 (by decide)]; simp only [registers]; decide +kernel
theorem field : Versions.wordView (memory first) (box.base first + BitVec.ofNat 64 8) 8 0x100000020#64 := by
  rw [there, ← BitVec.ofNat_add]; exact (bytes_ (a := 0x100000008) (n := 8) (x := 0x100000020#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
def box_is : Memory.Contents box.parts := (#v[0x100000020#64], ())
def held : header.Held := ⟨(box_is, ()), (), (), (), (), (), ()⟩
theorem box_given : Memory.BlockGiven box machine first box_is := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Memory.Holds.field field trivial, valid_free _ (by decide) _⟩, fun h => absurd rfl h⟩ <;> rw [there]
  · decide
  · decide
  · decide
  · exact readable (by decide) (by decide)
theorem data_ : data held = 0x100000020#64 := rfl
theorem block_ : block held = [(0x100000020#64, 0)] := by decide

/-! ## The allocator's memory: four bytes for `errno`, and one block of 16 bytes that is given out -/
def begin_ : Own where
  bytes := fun _ q => bytes 0x100000040#64 4 q
  errno := 0x100000040#64
  given := fun _ p m => p = 0x100000020#64 ∧ m = 16
  whole := fun q => bytes 0x100000040#64 4 q ∨ bytes 0x100000020#64 16 q
  comes := fun _ _ _ _ => False
theorem lies {a n : Nat} {q : BitVec 64} (small : a + n < 2^64) : bytes (BitVec.ofNat 64 a) n q → a ≤ q.toNat ∧ q.toNat < a + n := by
  rintro ⟨i, hi, rfl⟩
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
theorem tidy : begin_.Tidy [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p m ⟨rfl, rfl⟩; decide
  · rintro p m k ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro p m ⟨rfl, rfl⟩ q a b
    have := lies (a := 0x100000020) (n := 16) (by decide) a
    have := lies (a := 0x100000040) (n := 4) (by decide) b
    omega
  · rintro p m p' k ⟨rfl, _⟩ ⟨rfl, _⟩ ne; exact absurd rfl ne
theorem fair : (Says.described takesOne).Fair user := by
  refine ⟨nofun, fun _ _ _ => ⟨⟨⟨(), (), ⟨(), (), (), (), (), ()⟩, []⟩, rfl⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨?_, rfl⟩⟩
  rfl
theorem ret_code : machine.code 0x80030000#64 0xd65f03c0#32 := ⟨0x80030000, by decide +kernel, rfl, by decide +kernel⟩
theorem apart : Through.Apart 0x80030000#64 [code base] := by
  intro f mem
  cases List.mem_singleton.mp mem
  exact (by decide +kernel : (0x80030000#64).toNat + 4 ≤ (Layout.pc (code base).pc (code base).text 0).toNat ∨ (Layout.pc (code base).pc (code base).text 0).toNat + 4 * (code base).text.count ≤ (0x80030000#64).toNat)
theorem distinct : header.Distinct base first := by
  show (([arg 64 first 1]).filter fun p => decide (p ≠ 0#64)).Nodup
  rw [target]; decide
/-- The memory that `own_exists` gives: it begins like `begin_`, and in it `release` keeps what is assumed. -/
structure Fits (own : Own) : Prop where
  errno : own.errno = 0x100000040#64
  whole : ∀ q, own.whole q ↔ bytes 0x100000040#64 4 q ∨ bytes 0x100000020#64 16 q
  bytes_ : ∀ q, own.bytes [] q ↔ bytes 0x100000040#64 4 q
  given : ∀ p m, own.given [] p m ↔ p = 0x100000020#64 ∧ m = 16
  holds : ∀ touch, release.Holds user header.caller base own machine first [code base] [release.far base own first] touch 0
theorem fits : ∃ own, Fits own := by
  obtain ⟨own, e, w, b, g, _, _, h⟩ := own_exists header models base begin_ machine first
    (fun a mem => by cases List.mem_singleton.mp mem; rfl) ⟨fair, trivial⟩ ⟨by decide, by decide⟩ safe
    (fun a mem _ _ => by
      cases List.mem_singleton.mp mem
      have e : release.entry.start base first = 0x80030000#64 := target
      rw [e]; exact ⟨⟨_, ret_code⟩, fun _ => apart⟩)
    (by intro a mem; cases List.mem_singleton.mp mem; intro bad; cases bad) distinct (fun _ => tidy) (fun i hi => ⟨i, hi, rfl⟩)
  exact ⟨own, e, w, b, g, fun touch => (h touch).1 nofun⟩

variable {own : Own}
theorem Fits.starts (f : Fits own) : own.Starts (block held) := by
  rw [block_]
  intro q
  rw [f.whole, f.bytes_]
  refine or_congr Iff.rfl ⟨fun b => ⟨_, List.mem_singleton_self _, 16, (f.given _ _).mpr ⟨rfl, rfl⟩, b⟩, ?_⟩
  rintro ⟨b, mem, m, given, inside⟩
  cases List.mem_singleton.mp mem
  obtain ⟨_, rfl⟩ := (f.given _ _).mp given
  exact inside
theorem Fits.range (f : Fits own) {q : BitVec 64} (w : own.whole q) : 0x100000020 ≤ q.toNat ∧ q.toNat < 0x100000044 := by
  rcases (f.whole q).mp w with w | w
  · have := lies (a := 0x100000040) (n := 4) (by decide) w; omega
  · have := lies (a := 0x100000020) (n := 16) (by decide) w; omega
theorem Fits.heap (f : Fits own) : HeapGiven own machine (block held) := by
  rw [block_]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by decide, fun q w => ⟨q, ⟨?_, ?_⟩, rfl⟩⟩
  · intro p m h; exact tidy.pos p m ((f.given p m).mp h)
  · intro p m k h h'; exact tidy.one p m k ((f.given p m).mp h) ((f.given p k).mp h')
  · intro p m h q i o; exact tidy.out p m ((f.given p m).mp h) q i ((f.bytes_ q).mp o)
  · intro p m p' k h h'; exact tidy.apart p m p' k ((f.given p m).mp h) ((f.given p' k).mp h')
  · intro b mem
    cases List.mem_singleton.mp mem
    exact ⟨by decide, 16, by decide, by decide, (f.given _ _).mpr ⟨rfl, rfl⟩⟩
  · have := f.range w; omega
  · have := f.range w; omega

/-! ## The areas -/
def two : List Memory.Area := [⟨true, 0x100000060#64, 64⟩, ⟨false, 0x100000000#64, 16⟩]
theorem areas_ : header.allAreas base first () 64 held = two := by
  show [(⟨true, below first 64, 64⟩ : Memory.Area), ⟨false, box.base first, 16⟩] = _
  rw [below_, there]; rfl
theorem Fits.away (f : Fits own) : ∀ a ∈ two, ∀ q, bytes a.start a.size q → ¬ own.whole q := by
  intro a mem q i w
  have := f.range w
  simp only [two, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have := lies (a := 0x100000060) (n := 64) (by decide) i; omega
  · have := lies (a := 0x100000000) (n := 16) (by decide) i; omega
theorem known (f : Fits own) : Known machine first own held (header.allAreas base first () 64 held) :=
  ⟨box_given, room_, f.starts, f.heap, fun q i => f.away _ List.mem_cons_self q (by rw [below_] at i; exact i), rfl, rfl⟩

/-! ## This call really comes to `release`, with the block -/
theorem used (f : Fits own) : ∃ j, ∃ d ∈ release.places j, ∃ h v, Comes header.outside [release.far base own first] own machine first release.entry j (base + BitVec.ofNat 64 d) (release.entry.start base first) h v ∧
    Owed machine first release.entry j (release.entry.start base first) release.room v ∧ (release.contract user header.caller base own h).Owes release.room machine v ∧ ∀ r, release.outside = .system (.takes r) → arg 64 v r ≠ 0#64 := by
  have mine : NoFar (accessPlan base) [release.far base own first] := by
    refine .of only (fun g mem => ?_) fun g mem => ?_
    · rw [List.mem_singleton.mp mem, first_ base (by decide)]; decide
    · cases List.mem_singleton.mp mem
      rw [show (release.far base own first).target = 0x80030000#64 from target]; exact apart
  obtain ⟨out, n, a, word_, steps⟩ := path loaded_ safe det (known f)
  obtain ⟨u, moved, here, snap, log⟩ := steps first entered ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩
  obtain ⟨v, jumps, walk, regs, height, _⟩ := Through.stepBr (target := arg 64 first 1) safe det word_ (by rw [target]; exact ⟨_, ret_code⟩) (by decide) a.x16 here snap
  have top : v.regs.SP_EL0 = first.regs.SP_EL0 := height.trans a.sp
  have x0 : arg 64 v 0 = data held := by rw [arg_of v 0 (by decide), Vector.ext_iff.mp regs 0 (by decide)]; exact a.x0
  refine ⟨.last, 0x568, List.mem_singleton_self _, [], v, ⟨u, mine.passed .start log, here, jumps, .ofWalks walk⟩, ⟨jumps.there, ⟨?_, top⟩, ?_, ?_⟩, owes (known f) top x0, ?_⟩
  · exact (Vector.ext_iff.mp regs 30 (by decide)).trans ((a.high 30 (by decide) (by decide)).trans link)
  · rw [top]; exact room_.bytes.carry walk
  · rw [top]; exact room_.aligned
  · intro r e
    cases e
    rw [x0]; decide

theorem ordinary : Ordinary header.blocks header.arrays first held.blocks held.arrays := by
  have e : Memory.areas first header.blocks held.blocks ++ arrayAreas first header.arrays held.arrays = [⟨false, 0x100000000#64, 16⟩] := by
    show [(⟨false, box.base first, 16⟩ : Memory.Area)] = _; rw [there]
  refine ⟨?_, ?_, trivial⟩ <;> rw [e] <;> decide
/-- ONE call in which all premises hold, the struct is there, and `release` is really called with a block. -/
theorem call {full : Bool} {used_ : Option Nat} (which : used_ = none ∨ used_ = some 0) : Joint.Example header .anywhere full used_ none models allowed (fun _ _ => 64) 64 (exactly value) handed := by
  obtain ⟨own, f⟩ := fits
  refine ⟨base, accessPlan base, machine, first, own, (), held, ⟨by decide, by decide⟩, loaded_, safe, det, entered, by decide, link, ⟨[⟨0, 0, 0, 0, none, .none, []⟩], over [0x100000020#64], nofun, rfl, trivial⟩, nofun, nofun, nofun,
    ⟨fun _ => f.holds _, trivial⟩, ?_, ?_, ⟨nofun, nofun, trivial, trivial, nofun, ⟨box_given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩, ?_, by rw [stackPointer]; decide, fun _ => room_, rfl, ?_,
    fun _ => ?_, nofun, ?_, fun _ => ⟨nofun, ?_⟩, fun _ => ⟨?_, fun i hi => ?_⟩, fun _ => ⟨?_, only⟩, fun _ => ⟨?_, ordinary, trivial, trivial, nofun⟩, nofun, distinct⟩
  · intro k e
    rcases which with w | w
    · rw [w] at e; cases e
    · rw [w] at e; cases e; exact used f
  · intro a mem no
    cases List.mem_singleton.mp mem; cases no
  · show arg 64 first 1 ≠ 0#64; rw [target]; decide
  · show ApartAll [] (header.allAreas base first () 64 held ++ []); rw [List.append_nil, areas_]; exact apart_below (by decide +kernel)
  · unfold Header.Small; decide
  · show ApartAll (oneRoot header.blocks header.arrays) [⟨true, below first 64, 64⟩, ⟨true, box.base first, 16⟩]
    rw [below_, there]; exact apart_below (by decide +kernel)
  · rw [handed_same]; exact f.starts
  · rw [handed_same]
    show AwayOr own 64 first (block held) (header.allAreas base first () 64 held)
    rw [areas_, block_]
    refine ⟨?_, fun a mem => .inl (f.away a mem)⟩
    intro a mem
    cases List.mem_singleton.mp mem
    rw [below_]; exact f.away _ List.mem_cons_self
  · rw [f.bytes_, f.errno]; exact ⟨i, hi, rfl⟩
  · rw [handed_same]; exact f.heap
  · show ∀ a ∈ [(⟨false, box.base first, 16⟩ : Memory.Area)], 0 < a.size
    simp
theorem possible : (Says.described takesOne).Possible 64 header.library user := by
  obtain ⟨own, f⟩ := fits
  obtain ⟨_, _, _, h, v, _, _, o, _⟩ := used f
  exact ⟨base, own, h, machine, v, ⟨by decide, by decide⟩, o.1⟩
end CertiFFI.Card.Tests.Drop.Example

namespace CertiFFI.Card.Tests.Drop
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
theorem places (base : BitVec 64) : MemoryOutside header base ∧ AssumedOutside header base ∧ PlacesInside header base := by
  refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
  · intro a mem d no
    cases List.mem_singleton.mp mem; cases no
  · intro a mem d place
    cases List.mem_singleton.mp mem
    cases List.mem_singleton.mp place
    exact ⟨code base, List.mem_cons_self, 2, (by show 2 < 3; decide), (at_br base).symm⟩
/-- The certificate for the whole function. CONDITIONAL on `release`. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] allowed (fun _ _ => 64) 64 none (fun _ => exactly value) handed where
  sound := rfl
  settled := nofun
  fair _ := ⟨⟨Example.fair, Example.possible⟩, trivial⟩
  outside := fun base _ _ => places base
  aligned := fun base _ _ => (by decide +kernel : (((List.range 3).all fun i => width i == Claim.align (listing.op i)) && true) = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.call (.inl rfl)⟩
  leaves i := i.elim0
  pointers := by
    intro k a some_ _
    match k, some_ with
    | 0, _ => exact ⟨(), none, Example.call (.inr rfl)⟩
  works := fun _ base _ low => works base low
/-- One ordinary call meets every condition. That the assumption about `release` is true in it comes from `own_exists`, not from a real function. -/
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .anywhere true none none models allowed (fun _ _ => 64) 64 (exactly value) handed := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] allowed (fun _ _ => 64) 64 none (fun _ => exactly value) handed := result
end CertiFFI.Card.Tests.Drop
end
