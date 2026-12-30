/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.cell.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimOwnGives
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `cell` in which all premises hold together, in a file that lies at 0x80000000: v is 7, the variable at 0x80020000 holds 0x80030000, where one instruction (`ret`) stands. The stack ends at 0x100001300. The allocator's own memory is 64 bytes at 0x100000000. Then the whole certificate, and a proof that a new block of 4 bytes fits there. -/
noncomputable section
namespace OpenDoor.cell.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open Platform.Linked Steps.cell
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The machine -/
abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
abbrev dataAt : Nat := 0x100000000
def page (i : Nat) : BitVec 8 :=
  if 0x80000230 ≤ i ∧ i < 0x80000264 then (listing.words ((i - 0x80000230) / 4)).extractLsb' (8 * ((i - 0x80000230) % 4)) 8 else
  if 0x80030000 ≤ i ∧ i < 0x80030004 then (0xd65f03c0#32).extractLsb' (8 * (i - 0x80030000)) 8 else
  if i = 0x80020002 then 3 else if i = 0x80020003 then 0x80 else 0
def sites : List Nat := (List.range 13).map (0x80000230 + 4 * ·) ++ [0x80030000]
def pages : Mapping := mappingFor sites dataAt [0x100000, 0x100001, 0x80020]
abbrev machine : Env := outputEnv page sites home dataAt 0x1300
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 7).setIfInBounds 30 home, 0x100001300, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x80000230#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem window : pages.outputOK dataAt 0x1300 = true := Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 0x1300 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded_ : Steps.cell.Loaded (image base) (accessPlan base) machine :=
  OpenDoor.cell.loaded (by decide) (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000230 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x80000230) rfl checked (by decide +kernel)
theorem only : OnlyThese (accessPlan base) [code base] := by
  intro p x e
  simp only [accessPlan, Layout.plan] at e
  split at e
  · next ok => exact ⟨_, List.mem_singleton_self _, _, ok.1, ok.2⟩
  · cases e
theorem sp : first.regs.SP_EL0 = 0x100001300#64 := rfl
theorem link : first.regs.gpr[30] = machine.ret := by decide +kernel
theorem below_ : below first 4640 = 0x1000000e0#64 := by rw [below, sp]; decide
theorem budget : ByteBudget machine first 0x100000000 0x1300 :=
  byteBudget (d := args) 0x80000230#64 window 0x100000000 0x1300 (by decide) (by decide) (by decide +kernel) rfl
theorem stack : StackGiven 4640 machine first := by
  have last := budget.slice 14 4640 (by decide)
  exact ⟨by rw [below_]; exact last, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩

/-! ## The variable -/
theorem value_ : ReadOK first (memory first) (BitVec.ofNat 64 0x80020000) 8 0x80030000#64 :=
  readElement (d := args) pages 0x80000230#64 0x80020000 8 0x80030000#64 rfl (by decide +kernel) (by decide +kernel)
theorem hook_ : hook.start base = BitVec.ofNat 64 0x80020000 := by decide
theorem view : Versions.wordView (memory first) (hook.start base + BitVec.ofNat 64 0) 8 0x80030000#64 := by
  rw [hook_, BitVec.add_zero]; exact value_.bytes
def held : header.Held := ⟨(), (), ((#v[0x80030000#64], ()), ()), (), (), (), ()⟩
theorem given : VariableGiven base hook machine first held.vars.1 := by
  refine ⟨by rw [hook_]; decide, by decide, ⟨?_, Memory.Holds.field view trivial⟩, nofun⟩
  rw [hook_]
  exact ⟨⟨value_.low, value_.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, value_.bytes j hj⟩⟩
theorem aim : target base first = 0x80030000#64 := by
  have v := view
  rw [BitVec.add_zero] at v
  exact number_of_view v
theorem there : (∃ i, machine.code (target base first) i) ∧ Through.Apart (target base first) [code base] := by
  rw [aim]
  refine ⟨⟨0xd65f03c0#32, 0x80030000, by decide +kernel, rfl, by decide +kernel⟩, ?_⟩
  intro f mf; cases List.mem_singleton.mp mf; decide +kernel
theorem distinct : header.Distinct base first := List.pairwise_singleton _ _
theorem available : ∀ a ∈ header.assumed, a.outside ≠ .quiet → a.entry.start base first ≠ 0#64 →
    (∃ i, machine.code (a.entry.start base first) i) ∧ (a.entry.pointer = true → Through.Apart (a.entry.start base first) [code base]) := by
  intro a mem _ _
  cases List.mem_singleton.mp mem
  exact ⟨there.1, fun _ => there.2⟩

/-! ## The areas -/
abbrev regions : List Memory.Area := [⟨true, 0x1000000e0#64, 4640⟩, ⟨false, 0x80020000#64, 8⟩]
theorem areas_ : header.allAreas base first () 4640 held = regions := by
  show [(⟨true, below first 4640, 4640⟩ : Memory.Area), ⟨false, hook.start base, 8⟩] = _
  rw [below_, hook_]
theorem apart : Versions.Apart 0x1000000e0#64 4640 0x80020000#64 8 := by
  intro i hi
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega
theorem apartAll (w : Bool) (meet : List (Nat × Nat × Meet)) : ApartAll meet [⟨true, 0x1000000e0#64, 4640⟩, ⟨w, 0x80020000#64, 8⟩] := by
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact .inr (.inl apart)

/-! ## The allocator's memory: 64 bytes, no block given out yet -/
def pool (q : BitVec 64) : Prop := Claim.bytes 0x100000000#64 64 q
def begin_ : Own where
  bytes := fun _ => pool
  errno := 0x100000000#64
  given := fun _ _ _ => False
  whole := pool
  comes := fun _ _ _ _ => False
theorem tidy : begin_.Tidy [] := ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
theorem lies {a n : Nat} {q : BitVec 64} (small : a + n < 2^64) : Claim.bytes (BitVec.ofNat 64 a) n q → a ≤ q.toNat ∧ q.toNat < a + n := by
  rintro ⟨i, hi, rfl⟩
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
/-- A memory of the allocator that begins so. -/
structure Fits (own : Own) : Prop where
  errno : own.errno = 0x100000000#64
  whole : ∀ q, own.whole q ↔ pool q
  bytes_ : ∀ q, own.bytes [] q ↔ pool q
  given : ∀ p m, ¬ own.given [] p m
theorem Fits.begins : Fits begin_ := ⟨rfl, fun _ => .rfl, fun _ => .rfl, fun _ _ h => h⟩
variable {own : Own}
theorem Fits.starts (f : Fits own) : own.Starts [] := fun q => (f.whole q).trans (f.bytes_ q).symm
theorem Fits.heap (f : Fits own) : HeapGiven own machine [] := by
  refine ⟨⟨fun p m h => (f.given p m h).elim, fun p m _ h => (f.given p m h).elim, fun p m h => (f.given p m h).elim, fun p m _ _ h => (f.given p m h).elim⟩, nofun, List.nodup_nil, fun q w => ⟨q, ⟨?_, ?_⟩, rfl⟩⟩
  all_goals
    have := lies (a := 0x100000000) (n := 64) (by decide) ((f.whole q).mp w)
    have : dataAt = 0x100000000 := rfl
    omega
theorem Fits.away (f : Fits own) : AwayFrom own (header.allAreas base first () 4640 held) := by
  rw [areas_]
  intro a mem q i w
  have := lies (a := 0x100000000) (n := 64) (by decide) ((f.whole q).mp w)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have := lies (a := 0x1000000e0) (n := 4640) (by decide) i; omega
  · have := lies (a := 0x80020000) (n := 8) (by decide) i; omega
theorem Fits.clear (f : Fits own) : Clear own first := fun q hit => f.away _ List.mem_cons_self q hit

/-! ## The function really comes to its call -/
section
variable {base : BitVec 64} {E : Env} {plan : AccessPlan} {s v : State} {m : header.Held} {p errno : BitVec 64} {lib : BitVec 64 → Prop}
/-- For every start: up to the call through the variable. -/
theorem comesOf (l : Steps.cell.Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code) (page : base.toNat % 4096 = 0) (start : At E (site (image base) 0) s)
    (st : StackGiven (32 + 4608) E s) (clear : Clear own s) (aim : target base s = pointer m) (set_ : pointer m ≠ 0#64)
    (there : (∃ i, E.code (target base s) i) ∧ Through.Apart (target base s) [code base]) (apartFar : NoFar plan (calls base s own))
    (varLow : (base + 0x20000#64).toNat + 8 ≤ 2^55) (varUnit : (base + 0x20000#64).toNat % 8 = 0)
    (read3 : ReadOK s (path0.after2 (image base) (initial s)).V (base + 0x20000#64) 8 (pointer m)) :
    ∃ v, header.ComesTo ((), ()) base E s own 0 malloc () .call [] v ∧ Through.Came E (target base s) (site (image base) 7) s (before base s m) v := by
  have grant := Library.StackGiven.frame st (by decide) (by decide)
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a4 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) (loc4 base s (pointer m))
  have span3 : SpanAt (touch (own := own) base s m []) (base + 0x20000#64) 8 8 :=
    ⟨varLow, varUnit, fun i hi => .inl ⟨⟨⟨false, hook.start base, 8⟩, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), i, hi, rfl⟩, nofun⟩⟩
  obtain ⟨u, _, cursor, snap, log⟩ := path0.body (img := image base) l good det s (touch (own := own) base s m []) (initial s) (pointer m)
    (stack_scope [] a0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) a0.2
    (by rw [load_at page]; exact span3) (by rw [load_at page]; exact read3)
    (stack_scope [] a4.1) a4.2 (FrameSlots.aligned grant 0 (by decide) (loc0 s)) s start (startSnap s)
  have row := callSite l st aim
  obtain ⟨v, jump, walk, regs, height, mem⟩ := Through.stepBlr good det row.code there.1 row.hrn row.reg cursor snap
  have e : Through.Came E (target base s) (site (image base) 7) s (before base s m) v := ⟨jump.there, walk, regs, height, mem⟩
  have pc7 : site (image base) 7 = base + BitVec.ofNat 64 0x24c := site_ base 7
  have stay : StaysFor own.leaves s v := .ofWalks walk
  refine ⟨v, ⟨.here, by rw [show malloc.entry.start base s = target base s from rfl, aim]; exact set_, ⟨0x24c, List.mem_singleton_self _, u, apartFar.passed .start log, by rw [← pc7]; exact cursor, jump, stay⟩, ⟨jump.there, ?_, ?_, ?_⟩, ⟨trivial, trivial⟩⟩, e⟩
  · have k : ∃ w, E.code (site (image base) 7 + 4#64) w := row.resume
    rwa [← e.link] at k
  · rw [height]
    exact stay.budget row.stack fun q b => .inl (clear q (Library.lent_in (stack_at base s m) b))
  · rw [height]; exact row.level
/-- A block that fits at the start still fits when the call begins, if it lies outside the stack. -/
theorem fitsAt (fit : Fitting E lib errno s p 4) (off : ∀ q, lib q → ¬ Library.Stack 4640 s q)
    (e : Through.Came E (target base s) (site (image base) 7) s (before base s m) v) : Fitting E lib errno v p (arg 64 v 0).toNat := by
  have four_ : arg 64 v 0 = 4#64 := by
    rw [arg_64 v 0 (by decide), e.reg 0 (by decide) (by decide)]; exact (regs_before base s m).1
  rw [four_]
  refine ⟨fit.some, fit.low, fit.aligned, fit.outOf, fit.notErrno, Walks.usable (n := 4) e.walk fit.usable ?_, fit.reach⟩
  intro i hi
  have eq : memory v (p + BitVec.ofNat 64 i) = memory s (p + BitVec.ofNat 64 i) :=
    (e.mem _ (heap_low fit.usable.read.low hi)).trans (Library.outside_frame (room := 4608) (memory_before base s m).2 _ fun stk => off _ (fit.outOf _ ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _), rfl⟩) stk)
  rw [eq]; exact fit.usable.read.present i hi
end

theorem noFar : NoFar (accessPlan base) (calls base first own) := by
  refine .of only (fun f mem => ?_) fun f mem => ?_
  · cases List.mem_singleton.mp mem; decide +kernel
  · cases List.mem_singleton.mp mem; exact there.2
theorem read3 : ReadOK first (path0.after2 (image base) (initial first)).V (base + 0x20000#64) 8 (pointer held) := by
  have at_ : base + 0x20000#64 = BitVec.ofNat 64 0x80020000 := by decide
  rw [at_]
  refine ⟨fun j hj => (Library.outside_frame (room := 4608) (first_store base first).2 _ fun stk => ?_).trans (value_.bytes j hj), value_.normal, value_.low⟩
  have s1 : Claim.bytes (below first 4640) 4640 (BitVec.ofNat 64 0x80020000 + BitVec.ofNat 64 j) := stk
  rw [below_] at s1
  have := lies (a := 0x1000000e0) (n := 4640) (by decide) s1
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat] at this
  omega
theorem comes (f : Fits own) : ∃ v, header.ComesTo ((), ()) base machine first own 0 malloc () .call [] v ∧
    Through.Came machine (target base first) (site (image base) 7) first (before base first held) v :=
  comesOf loaded_ safe (det checked) (by decide) entered stack f.clear aim (by decide) there noFar (by decide) (by decide) read3

/-! ## The example call -/
theorem fits : ∃ own, Fits own ∧ ∀ touch, malloc.Holds () header.caller base own machine first [code base] (calls base first own) touch 0 := by
  obtain ⟨own, e, w, b, g, _, _, h, _⟩ := own_gives_new header ((), ()) base begin_ machine first
    (fun a mem => by cases List.mem_singleton.mp mem; rfl) ⟨trivial, trivial⟩ ⟨by decide, by decide⟩ safe available
    (fun a mem => by cases List.mem_singleton.mp mem; exact fun told => absurd told (by decide))
    distinct (fun _ => tidy) (fun i hi => ⟨i, by omega, rfl⟩)
  exact ⟨own, ⟨e, w, b, fun p m => (g p m).mp⟩, fun touch => (h touch).1 nofun⟩
theorem call {full : Bool} {used : Option Nat} (which : used = none ∨ used = some 0) :
    Joint.Example header .anywhere full used none ((), ()) allowed (fun _ _ => 4640) 4640 value := by
  obtain ⟨own, f, holds⟩ := fits
  refine ⟨base, accessPlan base, machine, first, own, (), held, ⟨by decide, by decide⟩, loaded_, safe, det checked, entered, by decide, link,
    ⟨[], .returns ⟨0#64, (), left, []⟩, fun _ => rfl, .inl rfl, trivial⟩, nofun, nofun, nofun, ⟨fun _ => holds _, trivial⟩, ?_, ?_,
    ⟨nofun, nofun, trivial, trivial, fun w mem => .inl (by rw [List.mem_singleton.mp mem]), trivial, trivial, trivial, ⟨given, trivial⟩, trivial, trivial, trivial⟩,
    show (0x80030000#64 : BitVec 64) ≠ 0#64 by decide, by rw [sp]; decide, fun _ => stack, rfl, ?_, fun _ => ?_, nofun, ?_,
    fun _ => ⟨nofun, f.starts⟩, fun _ => ⟨f.away, fun i hi => ?_⟩, fun _ => ⟨f.heap, only⟩, fun _ => ⟨nofun, ⟨nofun, by decide, trivial⟩, trivial, trivial, nofun⟩, nofun, distinct⟩
  · intro k e
    rcases which with rfl | rfl
    · cases e
    · cases e
      obtain ⟨v, ⟨_, _, ⟨d, md, came⟩, owed, due⟩, _⟩ := comes f
      exact ⟨.call, d, md, [], v, came, owed, due, fun _ => nofun⟩
  · intro a mem no
    cases List.mem_singleton.mp mem; cases no
  · rw [areas_]; exact apartAll _ _
  · unfold Header.Small; decide +kernel
  · show ApartAll (oneRoot [] []) [(⟨true, below first 4640, 4640⟩ : Memory.Area), ⟨true, hook.start base, 8⟩]
    rw [below_, hook_]; exact apartAll _ _
  · rw [f.bytes_, f.errno]
    exact ⟨i, by omega, rfl⟩

/-! ## A new block of 4 bytes fits -/
theorem fit : Fitting machine pool 0x100000000#64 first 0x100000010#64 4 := by
  have incl : ∀ q, Claim.bytes 0x100000010#64 4 q → pool q := by
    rintro q ⟨i, hi, rfl⟩
    exact ⟨16 + i, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + BitVec.ofNat 64 i) (by decide)⟩
  have rd : ReadOK first (memory first) (BitVec.ofNat 64 0x100000010) 4 0#32 :=
    readElement (d := args) pages 0x80000230#64 0x100000010 4 0#32 rfl (by decide +kernel) (by decide +kernel)
  have usable : Usable first 0x100000010#64 4 :=
    ⟨⟨⟨rd.low, rd.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, rd.bytes j hj⟩⟩, fun i hi => (budget.slice 1 16 (by decide)).byte i (by omega)⟩
  refine ⟨by decide, by decide, ?_, incl, ?_, usable, fun q h => Fits.begins.heap.reach q (incl q h)⟩
  · intro a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q h b
    have := lies (a := 0x100000010) (n := 4) (by decide) h
    have := lies (a := 0x100000000) (n := 4) (by decide) b
    omega
theorem ready : header.Ready allowed (fun _ _ => 4640) [] base (accessPlan base) machine first begin_ () held := by
  refine ⟨⟨by decide, by decide⟩, loaded_, safe, det checked, entered, by decide, link, nofun, nofun, nofun, ?_, ?_,
    ⟨nofun, nofun, trivial, trivial, fun w mem => .inl (by rw [List.mem_singleton.mp mem]), trivial, trivial, trivial, ⟨given, trivial⟩, trivial, trivial, trivial⟩,
    show (0x80030000#64 : BitVec 64) ≠ 0#64 by decide, by rw [sp]; decide, fun _ => stack, by rw [areas_]; exact apartAll _ _,
    Fits.begins.starts, Fits.begins.away, fun i hi => ⟨i, by omega, rfl⟩, Fits.begins.heap, only, nofun, distinct⟩
  · intro a mem _
    cases List.mem_singleton.mp mem; exact ⟨there.1, fun _ => there.2⟩
  · intro a mem no
    cases List.mem_singleton.mp mem; cases no
theorem calm_ : begin_.calm begin_.comes = begin_ := rfl
theorem g1 : ∃ v, header.ComesTo ((), ()) base machine first (begin_.calm begin_.comes) 0 malloc () .call [] v ∧ Fitting machine pool 0x100000000#64 v 0x100000010#64 (arg 64 v 0).toNat := by
  obtain ⟨v, came, e⟩ := comes Fits.begins
  exact ⟨v, by rw [calm_]; exact came, fitsAt fit (fun q lib stk => Fits.begins.clear q stk lib) e⟩
theorem g2 (v : State) (h : Fitting machine pool 0x100000000#64 v 0x100000010#64 (arg 64 v 0).toNat) : Fitting machine (begin_.bytes []) begin_.errno v 0x100000010#64 ((Size.reg 0).of v) .c := h
theorem handed_ : header.handed [] = [] := rfl
theorem g3 : header.Ready allowed (fun _ _ => 4640) (header.handed ((fun _ _ => [] : header.Seen → header.Held → List (BitVec 64 × Nat)) (header.seen first) held)) base (accessPlan base) machine first begin_ () held := by
  show header.Ready allowed (fun _ _ => 4640) (header.handed []) base (accessPlan base) machine first begin_ () held
  rw [handed_]; exact ready
/-- For any header: the parts of `ExampleGives`, for a function that is called first. -/
theorem parts {H : Header} {k : Nat} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)}
    {base : BitVec 64} {plan : AccessPlan} {E : Env} {s v : State} {own : Own} {hid : Hidden H.guard} {m : H.Held} {a : Assumption} {x : a.says.Model} {how : How} {z : Size} {al : Align} {p : BitVec 64}
    (ready : H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m) (came : H.ComesTo models base E s (own.calm own.comes) k a x how [] v)
    (out : a.outside = .system (.gives z al)) (fit : Fitting E (own.bytes []) own.errno v p (z.of v) al) : H.ExampleGives k models allowed stack handed :=
  ⟨base, plan, E, s, own, hid, m, ready, a, x, how, [], v, z, al, p, came, fun _ mem => absurd mem List.not_mem_nil, out, fit⟩
theorem gives : header.ExampleGives 0 ((), ()) allowed (fun _ _ => 4640) (fun _ _ => []) := by
  obtain ⟨v, came, fits⟩ := g1
  exact parts (a := malloc) (z := .reg 0) (al := .c) g3 came rfl (g2 v fits)
end OpenDoor.cell.Example

namespace OpenDoor.cell
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
theorem places (base : BitVec 64) (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) : MemoryOutside header base ∧ AssumedOutside header base ∧ PlacesInside header base := by
  refine ⟨⟨nofun, ?_⟩, ?_, ?_⟩
  · intro v mv f mf
    cases List.mem_singleton.mp mv
    cases List.mem_singleton.mp mf
    right
    show (Layout.pc (base + 0x230#64) listing 0).toNat + 4 * 13 ≤ (base + 0x20000#64).toNat
    rw [pc_shift, show Layout.pc 0x230#64 listing 0 = 0x230#64 from by decide +kernel, BitVec.toNat_add, BitVec.toNat_add]
    show (base.toNat + 0x230) % 2^64 + 4 * 13 ≤ (base.toNat + 0x20000) % 2^64
    omega
  · intro a mem d no
    cases List.mem_singleton.mp mem; cases no
  · intro a mem d place
    cases List.mem_singleton.mp mem; cases List.mem_singleton.mp place
    exact ⟨code base, List.mem_cons_self, 7, (by show 8 < 13; decide), (site_ base 7).symm⟩
/-- THE STATEMENT, for every load address, and its certificate. CONDITIONAL on `malloc`: assumed for the function whose address stands in the variable `do_malloc`. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ((), ())) [] [] allowed (fun _ _ => 4640) 4640 none (fun _ => value) where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, trivial⟩
  outside := places
  aligned _ _ _ := (by decide +kernel : alignedIn header.coded header.arrays (code 0) [] = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.call (.inl rfl)⟩
  leaves i := i.elim0
  pointers k a some_ _ := by
    match k, some_ with
    | 0, _ => exact ⟨(), none, Example.call (.inr rfl)⟩
  works := works
/-- One ordinary call meets every condition. That a real `malloc` does what is assumed is not shown. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ((), ())) [] [] allowed (fun _ _ => 4640) 4640 none (fun _ => value) := result
/-- The function comes to its call through the variable and asks for 4 bytes, and a new block of that size fits. -/
theorem Example.gives_at_0 : ∃ _ : Unit, header.ExampleGives 0 ((), ()) allowed (fun _ _ => 4640) (fun _ _ => []) := ⟨(), Example.gives⟩
end OpenDoor.cell
end
