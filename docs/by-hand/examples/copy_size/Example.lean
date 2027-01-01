/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.copy_size.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimBothTold
import CertiFFI.Card.Entry.CallSafety.JointClaimLent
import CertiFFI.Card.Entry.CallSafety.JointHeapRules
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformConstants
import CertiFFI.Card.Entry.CallSafety.PlatformVectorEntry
import CertiFFI.Card.Entry.CallSafety.AccessWindow
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.JointExampleFacts

import CertiFFI.Card.Entry.CallSafety.JointClaimTold
noncomputable section
namespace OpenDoor.copy_size.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Interrupt (SpanAt)
open Steps.copy_size IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

/-! ## Machine, pages, code, and entry state -/

abbrev base : BitVec 64 := BitVec.ofNat 64 0x100001e4 - (header.code 0#64).pc

def words_ : List (BitVec 32) :=
  [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0103f4, 0x97ffffcb, 0xaa0003f3, 0xb40000e0, 0xd2800200, 0x97ffffd0, 0xb4000060, 0xb9401261, 0xa9005001, 0xaa0003f3, 0xaa1303e0, 0xa94153f3, 0xa8c27bfd, 0xd65f03c0]

def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 :=
  (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

def page (i : Nat) : BitVec 8 :=
  if 0x100001e4 ≤ i ∧ i < 0x10000228 then wordByte words_ (i - 0x100001e4) else
  if 0x10000120 ≤ i ∧ i < 0x10000124 then wordByte [0xd65f03c0] (i - 0x10000120) else
  if 0x10000144 ≤ i ∧ i < 0x10000148 then wordByte [0xd65f03c0] (i - 0x10000144) else
  if 0x100000000 ≤ i ∧ i < 0x100000010 then BitVec.ofNat 8 (0x10000000100001000 >>> (8 * (i - 0x100000000))) else
  if 0x100001000 ≤ i ∧ i < 0x100001010 then BitVec.ofNat 8 (0x1 >>> (8 * (i - 0x100001000))) else
  if 0x100001010 ≤ i ∧ i < 0x100001018 then BitVec.ofNat 8 (0x18 >>> (8 * (i - 0x100001010))) else
  0#8

def sites : List Nat := (List.range 17).map (0x100001e4 + 4 * ·) ++ [0x10000120, 0x10000144]
abbrev stopPC : BitVec 64 := 0x5000#64
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1, 0x100001]
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 0x1fc0 64
abbrev args : CertiFFI.Card.Rules.Release.Export.SynCore.Input :=
  ⟨page, ((((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x1).setIfInBounds 30 stopPC), 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.Fp.state args mapping 0x100001e4#64

theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem det : CodeDet machine.code := Platform.Linked.det checked
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 0x1fc0 ∨ 0x2000 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

def plan : AccessPlan :=
  Layout.plan (fun _ => (header.code base).pc) (fun _ => (header.code base).width) [(header.code base).text]

theorem fn_code : ∀ i < (header.code base).text.count,
    machine.code (Layout.pc (header.code base).pc (header.code base).text i) ((header.code base).text.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites)
    (pc := Layout.pc (header.code base).pc (header.code base).text)
    (words := (header.code base).text.words) (count := (header.code base).text.count)
    (ret := stopPC) (by decide +kernel)

theorem placed : Layout.Placed plan machine (header.code base).pc (header.code base).text (header.code base).width :=
  Layout.placed (base := fun _ => (header.code base).pc) (width := fun _ => (header.code base).width)
    (ts := [(header.code base).text]) (by decide +kernel) (List.mem_singleton_self _) fn_code (by decide +kernel)

theorem entered : At machine (Layout.pc (header.code base).pc (header.code base).text 0) start := by
  have h := Platform.Linked.Fp.initialAt (d := args) (m := mapping) (sites := sites) (ret := stopPC)
    (i := 0x100001e4) rfl checked (by decide +kernel)
  exact (show Layout.pc (header.code base).pc (header.code base).text 0 = BitVec.ofNat 64 0x100001e4 by decide +kernel) ▸ h

theorem stop_low : machine.ret.toNat < 2^55 := by decide
theorem link_eq : start.regs.gpr[30] = machine.ret := by decide +kernel
theorem sp_eq : start.regs.SP_EL0 = 0x2000#64 := rfl
theorem sp_aligned : start.regs.SP_EL0.toNat % 16 = 0 := by rw [sp_eq]; decide
theorem fp_enabled : Simd.Enabled start := Platform.Linked.Fp.enabled (d := args) mapping 0x100001e4#64
theorem distinct : header.Distinct base start := by unfold Header.Distinct; decide +kernel
theorem aligned_all (l : Load) : l.All fun b =>
    alignedBoth header.unalignedLoads header.unalignedStores header.coded header.arrays (header.code b) (header.reaches b) = true :=
  header.aligned_everywhere (by decide +kernel) l

/-! ## Registers -/

theorem reg_x0 : start.regs.gpr[0] = 0x100000000#64 := by decide +kernel
theorem arg_x0 : arg 64 start 0 = 0x100000000#64 := by decide +kernel
theorem reg_x1 : start.regs.gpr[1] = 0x1#64 := by decide +kernel
theorem arg_x1 : arg 64 start 1 = 0x1#64 := by decide +kernel

/-! ## Extra code -/

theorem code_0 : machine.code 0x10000120#64 0xd65f03c0#32 :=
  ⟨0x10000120, by decide +kernel, rfl, by decide +kernel⟩
theorem code_0_unguarded : IsaWitness.Std.UserView.el0FetchGuarded? (seeReset start) 0x10000120#64 = some false := by
  rw [Platform.Linked.Fp.reset (d := args), Platform.Linked.Fp.unguarded (d := args)]
  exact (Platform.Linked.Mapping.byteOfRange (show mapping.rangeOK 0x10000120 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) 0x100001e4#64

/-! ## Writable pages, stack, and write ranges -/

theorem writable_pages_0 : mapping.outputOK 0x1000 4096 = true :=
  Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem stack_given : StackGiven 32 machine start := by
  have bb := Platform.Linked.Fp.budget (d := args)
    (Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := stopPC)
      0x100001e4#64 writable_pages_0 0x1fc0 64 (by decide) (by decide) (by decide +kernel) sp_eq)
  have mine : ByteBudget machine start (below start 32) 32 := bb.slice 2 32 (by decide)
  exact ⟨mine, by rw [sp_eq]; decide, by rw [sp_eq]; decide, sp_aligned⟩

/-! ## Readable memory ranges -/

theorem read_0_range : mapping.rangeOK 0x100000000 16 = true :=
  Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)
theorem read_0 : ReadOK start (memory start) 0x100000000#64 16 0x10000000100001000#(16 * 8) :=
  Platform.Linked.Fp.readElement (d := args) mapping 0x100001e4#64 0x100000000 16 0x10000000100001000#(16 * 8)
    rfl read_0_range (by decide +kernel)
theorem read_0_grant : Access.ReadGrant start 0x100000000#64 16 :=
  ⟨⟨read_0.low, read_0.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, read_0.bytes j hj⟩⟩
def read_0_vals : List (BitVec (8 * 8)) := [0x100001000#(8 * 8), 0x1#(8 * 8)]
theorem read_0_elem (i : Nat) (hi : i < 2) :
    ReadOK start (memory start) (0x100000000#64 + BitVec.ofNat 64 (8 * i)) 8 (read_0_vals[i]'hi) := by
  have eq_bytes : ∀ (idx : Fin 2) (j : Fin 8),
      (0x10000000100001000#(16 * 8)).extractLsb' (8 * (8 * idx.val + j.val)) 8 =
        (read_0_vals[idx.val]'idx.isLt).extractLsb' (8 * j.val) 8 := by decide +kernel
  exact ⟨
    fun j hj => by
      have h := read_0.bytes (8 * i + j) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.trans (congrArg some (eq_bytes ⟨i, hi⟩ ⟨j, hj⟩)),
    fun j hj => by
      have h := read_0.normal (8 * i + j) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add],
    by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega⟩
abbrev load_ : Load :=
  .fixed

theorem placed_base : load_.Placed base := ⟨by decide +kernel, by decide +kernel⟩

abbrev models_ : Models header.assumed :=
  models

abbrev allowed_ : header.Seen → header.Held → Prop :=
  fun _ _ => True

abbrev stack_ : header.Seen → header.Held → Nat :=
  fun _ _ => 32

abbrev value_ : header.Seen → header.Held → End header → Prop :=
  value

def own : Own :=
  { bytes := fun _ q => Claim.bytes 0x1fc0#64 32 q, errno := 0x1fc0#64, given := fun _ _ _ => False, whole := fun q => Claim.bytes 0x1fc0#64 32 q, comes := fun _ _ _ _ => False }

def guard : Hidden header.guard :=
  ()

def boxVals : Contents box.parts := (#v[0x100001000#64], #v[1#64], ())
def held : header.Held where
  blocks := (boxVals, ())
  arrays := ()
  vars := ()
  errno := ()
  coded := ()
  structs := ()
  lists := ()

/-- The item, as it stands in memory. -/
def itemBytes : List (Option (BitVec 8)) := (List.range 24).map fun i => some (page (0x100001000 + i))
theorem value_ok :
    ∃ replies e, (header.listed = [] → replies = []) ∧ value_ (header.seen start replies) held e ∧ e.Is none :=
  ⟨[⟨0, 0x100001000#64, 0, 0, none, .none, [[], itemBytes]⟩], answer 0x1fd0 [copied 0x1fd0 24#32 1], nofun, .inr ⟨show (0x100001000#64 : BitVec 64) ≠ 0#64 by decide, 0x1fd0, 24#32, by decide, by decide +kernel, rfl⟩, trivial⟩

theorem boxAt : box.base start = 0x100000000#64 := by show arg 64 start 0 = _; decide +kernel
theorem first : Versions.wordView (memory start) (box.base start + BitVec.ofNat 64 0) 8 0x100001000#64 := by rw [boxAt]; exact (read_0_elem 0 (by decide)).bytes
theorem count : Versions.wordView (memory start) (box.base start + BitVec.ofNat 64 8) 8 1#64 := by rw [boxAt]; exact (read_0_elem 1 (by decide)).bytes
theorem boxGiven : BlockGiven box machine start boxVals := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field first (Holds.field count trivial), valid_free _ (by decide) _⟩, fun h => (h rfl).elim⟩
  · rw [boxAt]; decide
  · rw [boxAt]; decide
  · rw [boxAt]; decide
  · rw [boxAt]; exact read_0_grant
theorem areas (meet : List (Nat × Nat × Meet)) (w : Bool) : ApartAll meet [⟨true, below start 32, 32⟩, ⟨w, box.base start, 16⟩] := by
  rw [boxAt, show below start 32 = 8160#64 from rfl]
  cases w <;> exact Platform.Linked.apart_known (by decide +kernel)
theorem called : machine.code (0 + BitVec.ofNat 64 0x10000120) 0xd65f03c0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => 0 + BitVec.ofNat 64 0x10000120)
    (words := fun _ => 0xd65f03c0#32) (count := 1) (ret := stopPC) (by decide +kernel) 0 (by decide)
theorem called2 : machine.code (0 + BitVec.ofNat 64 0x10000144) 0xd65f03c0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => 0 + BitVec.ofNat 64 0x10000144)
    (words := fun _ => 0xd65f03c0#32) (count := 1) (ret := stopPC) (by decide +kernel) 0 (by decide)

theorem pointers_ok :
    EachFrom (fun k a val => a.entry.pointer = true → a.Holds val header.caller base own machine start
      (header.code base :: header.reaches base) (header.fars base own start)
      (header.scope (header.allAreas base start guard 32 held ++ header.errnoArea own) (header.handed [])) k)
      0 header.assumed models_ :=
  ⟨nofun, nofun, trivial⟩

theorem named_ok :
    ∀ a ∈ header.assumed, a.entry.pointer = false →
      (∃ i, machine.code (a.entry.start base start) i) ∧ a.entry.start base start ≠ machine.ret ∧
      ∀ c ∈ header.allAreas base start guard 32 held ++ header.errnoArea own,
        ∀ i < 4, ¬ bytes c.start c.size (a.entry.start base start + BitVec.ofNat 64 i) :=
  by
    intro a m _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · refine ⟨⟨_, called⟩, show (0 + BitVec.ofNat 64 0x10000120 : BitVec 64) ≠ stopPC by decide, ?_⟩
      show ∀ c ∈ [(⟨true, below start 32, 32⟩ : Area), ⟨false, box.base start, 16⟩], ∀ i < 4, ¬ bytes c.start c.size (0x10000120#64 + BitVec.ofNat 64 i)
      rw [boxAt, show below start 32 = 8160#64 from rfl]
      intro c mc i hi ⟨j, hj, e⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mc
      rcases mc with rfl | rfl <;>
        have e := congrArg BitVec.toNat e <;>
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
    · refine ⟨⟨_, called2⟩, show (0 + BitVec.ofNat 64 0x10000144 : BitVec 64) ≠ stopPC by decide, ?_⟩
      show ∀ c ∈ [(⟨true, below start 32, 32⟩ : Area), ⟨false, box.base start, 16⟩], ∀ i < 4, ¬ bytes c.start c.size (0x10000144#64 + BitVec.ofNat 64 i)
      rw [boxAt, show below start 32 = 8160#64 from rfl]
      intro c mc i hi ⟨j, hj, e⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mc
      rcases mc with rfl | rfl <;>
        have e := congrArg BitVec.toNat e <;>
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega

theorem given_ok : header.given base machine start own guard held :=
  ⟨nofun, nofun, trivial, trivial, (fun w hw => by cases List.mem_singleton.mp hw; exact .inl rfl), ⟨boxGiven, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem allowed_ok : allowed_ (header.seen start) held :=
  trivial

/-- The load condition for the example. -/
abbrev moved_ : header.Seen → header.Held → Prop :=
  header.HoldsMoved load_ none allowed_ stack_ value_ fun _ _ => []

theorem moved_ok : moved_ (header.seen start) held :=
  allowed_ok

theorem stack_eq : stack_ (header.seen start) held = 32 :=
  rfl

theorem apart_ok : ApartAll header.meet (header.allAreas base start guard 32 held ++ header.errnoArea own) :=
  areas _ _

theorem small_ok : load_.anywhere? = true → header.Small base start 32 held (header.handed []) :=
  nofun

theorem apart_roots_ok :
    ApartAll (oneRoot header.blocks header.arrays)
      (⟨true, below start 32, 32⟩ ::
        ((header.argumentAreas start held ++ constantAreas 0 (guardData base header.guard guard)).map (fun a => { a with written := true }) ++
          constantAreas base (header.tables base) ++
          (variableAreas base header.vars ++ header.errnoArea own).map (fun a => { a with written := true })) ++
        (Memory.structAreas start header.structs held.structs).map (fun a => { a with written := true }) ++
        (Memory.bufferAreas start header.structs held.structs ++ Memory.textAreas start header.structs held.structs) ++
        (listAreas start header.lists held.lists).map (fun a => { a with written := true })) :=
  areas _ _

/-- The stack guard lies outside the code. Without `guard` in the header there is nothing to show. -/
theorem outside_ok : OutsideCode 0 (guardData base header.guard guard) (header.code base :: header.reaches base) := by
  unfold OutsideCode; decide +kernel

theorem full_ok :
    (∀ a ∈ header.argumentAreas start held, 0 < a.size) ∧
    Ordinary header.blocks header.arrays start held.blocks held.arrays ∧
    LongStructs header.structs held.structs ∧
    LongLists header.lists held.lists ∧
    ∀ a ∈ header.structAreas start held ++ listAreas start header.lists held.lists, 2^32 ≤ a.start.toNat :=
  by
    refine ⟨?_, ⟨?_, show 16 + 0 < 2^32 by decide, trivial⟩, trivial, trivial, nofun⟩
    · intro a ha
      cases List.mem_singleton.mp ha; show 0 < 16; decide
    · show ∀ a ∈ [(⟨false, box.base start, 16⟩ : Area)], 2^32 ≤ a.start.toNat
      rw [boxAt]; decide +kernel

abbrev itemAt : BitVec 64 := 0x100001000#64
theorem item_range : mapping.rangeOK 0x100001000 24 = true := Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)
theorem item : ReadOK start (memory start) itemAt 24 0x000000000000001800000000000000000000000000000001#(24 * 8) :=
  Platform.Linked.Fp.readElement (d := args) mapping 0x100001e4#64 0x100001000 24 _ rfl item_range (by decide +kernel)
theorem lies {a n : Nat} {q : BitVec 64} (small : a + n < 2^64) : Claim.bytes (BitVec.ofNat 64 a) n q → a ≤ q.toNat ∧ q.toNat < a + n := by
  rintro ⟨i, hi, rfl⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2^64), Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]
  omega
theorem away : AwayOr own 32 start [] (header.allAreas base start guard 32 held) := by
  show ∀ a ∈ [(⟨true, below start 32, 32⟩ : Area), ⟨false, box.base start, 16⟩], ∀ q, Claim.bytes a.start a.size q → ¬ Claim.bytes 0x1fc0#64 32 q
  rw [boxAt, show below start 32 = 8160#64 from rfl]
  intro a ma q hit w
  have w := lies (a := 0x1fc0) (n := 32) (by decide) w
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
  rcases ma with rfl | rfl
  · have := lies (a := 8160) (n := 32) (by decide) hit; omega
  · have := lies (a := 0x100000000) (n := 16) (by decide) hit; omega
theorem heap : HeapGiven own machine [] := by
  refine ⟨⟨nofun, nofun, nofun, nofun⟩, nofun, List.nodup_nil, fun q w => ⟨q, ⟨?_, ?_⟩, rfl⟩⟩
  all_goals
    have := lies (a := 0x1fc0) (n := 32) (by decide) w
    omega
theorem onlyThese : OnlyThese plan [header.code base] := by
  intro p x h
  change (if _ then some _ else none) = some x at h
  split at h
  · rename_i hc; exact ⟨header.code base, List.mem_cons_self .., _, hc.1, hc.2⟩
  · cases h
theorem own_ok :
    ((header.library || header.errno || header.enters) = true →
      (header.allocates = false → own.Steady) ∧ own.Starts (header.handed [])) ∧
    ((header.library || header.enters) = true →
      AwayOr own 32 start (header.handed []) (header.allAreas base start guard 32 held) ∧
      ∀ i < 4, own.bytes [] (own.errno + BitVec.ofNat 64 i)) :=
  ⟨fun _ => ⟨nofun, fun q => Iff.rfl⟩, fun _ => ⟨away, fun i hi => ⟨i, by omega, rfl⟩⟩⟩

theorem possible : Says.Possible 0 header.library (.described finding) model :=
  ⟨0, own, [], machine, start, ⟨rfl, by decide⟩, (owes (own := own) boxGiven (fun q hit x => away _ (List.mem_cons_of_mem _ List.mem_cons_self) q hit x)).1⟩


theorem possible2 : Says.Possible 0 header.library (.dealing making []) makeModel :=
  ⟨0, own, [], machine, { start with regs.gpr := start.regs.gpr.setIfInBounds 0 16 }, ⟨rfl, by decide⟩,
    (mkOwes (E := machine) (own := own) (h := []) (v := { start with regs.gpr := start.regs.gpr.setIfInBounds 0 16 }) (by decide +kernel)).1⟩

theorem makeFair : make.says.Fair makeModel := by
  refine ⟨nofun, fun c m ok => ⟨⟨_, _, ⟨rfl, .inl rfl⟩, rfl⟩, fun out gone h => ?_⟩, fun c c' m m' args _ blk arr _ _ _ => ⟨rfl, by
    have all64 (x : BitVec 64) : x.extractLsb' 0 64 = x := by simp
    have eq : c.x 0 = c'.x 0 := (all64 _).symm.trans ((args.1 ⟨0,0,64,[]⟩ List.mem_cons_self).trans (all64 _))
    change (c.x 0 = _) = (c'.x 0 = _)
    rw [eq]⟩⟩
  rcases h with ⟨rfl, rfl | ⟨p, nz, rfl⟩⟩
  · exact ⟨trivial,trivial,trivial,List.nodup_nil,nofun,nofun⟩
  · refine ⟨trivial,trivial,trivial,List.nodup_nil,nofun,fun f mf => ?_⟩
    cases List.mem_singleton.mp mf
    exact List.cons_ne_nil _ _
/-! ## Assembled example call -/

theorem example_ : Joint.Example header load_ true none none models_ moved_ stack_ 32 value_ :=
  ⟨base, plan, machine, start, own, guard, held, placed_base, placed, safe, det, entered, stop_low, link_eq,
    value_ok, nofun, fun _ => fp_enabled, nofun,
    (by simpa only [stack_eq] using pointers_ok), nofun,
    (by simpa only [stack_eq] using named_ok), given_ok, moved_ok, sp_aligned,
    fun _ => stack_eq ▸ stack_given, stack_eq,
    (by simpa only [stack_eq] using apart_ok),
    (by simpa only [stack_eq] using small_ok), outside_ok,
    (by simpa only [stack_eq] using apart_roots_ok), own_ok.1,
    (by simpa only [stack_eq] using own_ok.2), fun _ => ⟨heap, onlyThese⟩, fun _ => full_ok, nofun, distinct⟩
theorem ready : header.Ready allowed_ stack_ (header.handed []) base plan machine start own () held .fixed :=
  ⟨placed_base, placed, safe, det, entered, stop_low, link_eq, nofun, fun _ => fp_enabled, nofun,
    fun a m _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ⟨⟨_, called⟩, nofun⟩
      · exact ⟨⟨_, called2⟩, nofun⟩, fun a m p => (named_ok a m p).2, given_ok, trivial, sp_aligned, fun _ => stack_given,
    apart_ok, fun _ => Iff.rfl, away, fun i hi => ⟨i, by omega, rfl⟩, heap, onlyThese, nofun, distinct⟩
theorem comes : ∃ v, header.ComesTo models base machine start own 0 find model .call [] v ∧ Walks (seeReset start) (seeReset v) ∧
    PathCall.Entry machine (0 + BitVec.ofNat 64 0x10000120) (site image 4) start (entryOut start) v ∧
    ∀ q : BitVec 64, q.toNat < 2^55 → ¬ Claim.bytes (below start 32) 32 q → memory v q = memory start q := by
  have l : Layout.Placed plan machine (header.code base).pc (header.code base).text (header.code base).width := placed
  have stack : StackGiven (32 + 0) machine start := stack_given
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 start)
  have a2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (loc3 start)
  obtain ⟨u, moved, here, snap, log⟩ := path0.body (img := image) l safe det start _ (initial start) a0.1
    (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) a0.2 a2.1
    (FrameSlots.aligned grant 0 (by decide) (loc0 start)) a2.2 start entered (startSnap start)
  let a := entryOut start
  obtain ⟨fp, regA⟩ := regsA start
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 20 → a.g[j] = start.regs.gpr[j] := by
    intro j hj ne ne'
    unfold a; rw [regA]; simp [Ne.symm ne, Ne.symm ne']
  have spA := stack_at start
  obtain ⟨slotsA, mem⟩ := entry_memory start
  have row := Library.Site.of (library := [0 + BitVec.ofNat 64 0x10000120]) (target := 0 + BitVec.ofNat 64 0x10000120) (i := 4) l safe (by decide +kernel) ⟨_, called⟩ (List.mem_cons_self ..) stack spA (by decide) (by decide) (by decide)
  obtain ⟨v, ent⟩ := Return.enter (t := a) (scope := fun _ => False) safe det row.row ⟨(Run.refl machine u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry machine (0 + BitVec.ofNat 64 0x10000120) (site image 4) start a v := .ofEntered (u := u) (scope := fun _ => False) (plan := plan)
    ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have back : v.regs.gpr[30] = site image 4 + 4#64 := by
    rw [ent.snap.2.1, Return.link_lr]
    exact congrArg (· + 4#64) (show Layout.pc (header.code base).pc (header.code base).text 4 = site image 4 by decide +kernel)
  have same : ∀ q : BitVec 64, q.toNat < 2^55 → ¬ Claim.bytes (below start 32) 32 q → memory v q = memory start q := fun q low out =>
    (ev.snap.2.2.2.2 q low).trans (Library.outside_frame (room := 0) mem q out)
  have box_ : BlockGiven box machine v boxVals := passBox boxGiven ev.regs.walks ((ev.regs.regs 0 (by decide) (by decide)).trans (regsA 0 (by decide) (by decide) (by decide)))
    fun j hj => (ev.snap.2.2.2.2 _ (Library.untagged_at boxGiven.low hj)).trans (mem.keep (apartAt (areas [] false) 0 1 (by simp) (by simp) (by decide) rfl) j hj)
  have at2 : site image 4 = base + BitVec.ofNat 64 0x100001f4 := by decide +kernel
  have eq : box.base v = box.base start := (ev.regs.regs 0 (by decide) (by decide)).trans (regsA 0 (by decide) (by decide) (by decide))
  refine ⟨v, ⟨.here, by show (0 + BitVec.ofNat 64 0x10000120 : BitVec 64) ≠ 0#64; decide, ⟨0x100001f4, List.mem_singleton.mpr rfl, u, (noFar (s := start) (own := own) onlyThese).passed .start log, at2 ▸ here, ⟨ent.run, ent.cursor, by rw [back, here.1]⟩, StaysFor.ofWalks ev.snap.1⟩,
    ⟨ent.cursor, ?_, ?_, ?_⟩, owes box_ (fun q hit x => away _ (List.mem_cons_of_mem _ List.mem_cons_self) q (eq ▸ hit) x)⟩, ev.regs.walks, ev, same⟩
  · show ∃ x, machine.code v.regs.gpr[30] x
    rw [back]; exact row.resume
  · rw [ev.regs.sp]
    exact (StaysFor.ofWalks (P := fun _ => True) ev.snap.1).budget row.stack (fun _ _ => trivial)
  · rw [ev.regs.sp]; exact row.level
theorem lent_find : ∃ _ : Unit, header.ExampleLent 0 models_ allowed_ stack_ (fun _ _ => []) load_ := by
  refine ⟨(), ?_⟩
  obtain ⟨v, came, walk, ev, same⟩ := comes
  have stays : ∀ q : BitVec 64, Claim.bytes itemAt 24 q → memory v q = memory start q := fun q hit => by
    have h := lies (a := 0x100001000) (n := 24) (by decide) hit
    refine same q (by omega) fun s_ => ?_
    have := lies (a := 8160) (n := 32) (by decide) (show Claim.bytes (BitVec.ofNat 64 8160) 32 q from s_); omega
  have out : ∀ q, Claim.bytes itemAt 24 q → ¬ own.bytes [] q ∧ ¬ header.writes own (header.allAreas base start guard 32 held ++ header.errnoArea own) (header.handed []) [] q := fun q hit => by
    have h := lies (a := 0x100001000) (n := 24) (by decide) hit
    refine ⟨fun w => ?_, ?_⟩
    · have := lies (a := 0x1fc0) (n := 32) (by decide) w; omega
    · rintro (⟨a, ma, w, l⟩ | ⟨b, mb, _⟩)
      · have ma : a ∈ [(⟨true, below start 32, 32⟩ : Area), ⟨false, box.base start, 16⟩] := ma
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
        rcases ma with rfl | rfl
        · have := lies (a := 8160) (n := 32) (by decide) (show Claim.bytes (BitVec.ofNat 64 8160) 32 q from l); omega
        · cases w
      · cases mb
  have box_ : ∃ m, finding.Finds base own [] machine v m := came.2.2.2.2.1.2.2.elim fun m f => ⟨m, f.1⟩
  obtain ⟨m, finds⟩ := box_
  refine ⟨base, plan, machine, start, own, guard, held, ready, find, model, .call, [], v, ⟨⟨came, trivial, List.cons_ne_nil _ _, itemAt, by decide, ?_, ?_⟩, ?_⟩⟩
  · exact ⟨m, ⟨itemAt, (), ⟨((), ()), (), (), (), (), ()⟩, []⟩, finds, rfl, by show Claim.reg 64 (v.regs.gpr.setIfInBounds 0 itemAt) 0 = itemAt; simp [Claim.reg]⟩
  · intro l ml
    have e : find.lends.zip (lentFrom (memory v) itemAt [] find.lends) = [({ at_ := .result, size := 24, align := 8 }, some itemAt, 24)] := rfl
    rw [e] at ml
    obtain rfl := List.mem_singleton.mp ml
    refine ⟨itemAt, rfl, ⟨by decide, by decide, by decide, ⟨⟨item.low, fun j hj => walk.normal (item.normal j hj)⟩, fun j hj => ?_⟩, out⟩, fun q _ => changes q⟩
    show (memory v (itemAt + BitVec.ofNat 64 j)).isSome = true
    rw [stays _ ⟨j, hj, rfl⟩, item.bytes j hj]; rfl
  · intro c k suf
    have := suf.length_le; simp at this

/- A RET suffices for find. Here the box itself starts 24 readable bytes. -/
theorem ret_find {v : State} (came : header.ComesTo models base machine start own 0 find model .call [] v)
    (ev : PathCall.Entry machine (0 + BitVec.ofNat 64 0x10000120) (site image 4) start (entryOut start) v) :
    ∃ t, header.Answered models base machine start own [⟨0,v,t,.none⟩] ∧
      Joint.Passed (header.fars base own start) machine start [⟨0,v,t,.none⟩] t ∧
      At machine (site image 5) t ∧ atSnap v (initial v) t ∧ t.regs.gpr[0] = 0x100000000#64 := by
  let retPlan : AccessPlan := fun p => if p = 0x10000120#64 then some (.ret ⟨30⟩, 0) else none
  have row : Return.RetRow retPlan machine 0x10000120#64 := ⟨code_0, 0, rfl⟩
  obtain ⟨t, step, here, snap, log⟩ := Return.internal (scope := fun _ => False) safe det row
    (show ∃ w, machine.code v.regs.gpr[30] w from came.2.2.2.1.home) came.2.2.2.1.there (startSnap v) rfl
  have link : v.regs.gpr[30] = site image 5 := ev.regs.link.trans (by decide +kernel)
  have sp : t.regs.SP_EL0 = v.regs.SP_EL0 := snap.2.2.1
  have ret : Returns .quiet machine v t .none own [] := by
    refine ⟨⟨⟨here.1, sp⟩, 1, ?_⟩, rfl⟩
    intro main k
    obtain ⟨xs, ks, os, path, len, each⟩ := log.visits main k
    refine ⟨xs,ks,os,path,len,fun st mem bad => ?_⟩
    obtain ⟨_,_,op,al,r,_⟩ := each st mem
    have pc : st.pre.regs._PC = 0x10000120#64 := by
      unfold retPlan at r
      split at r
      · assumption
      · cases r
    rcases bad with b | b
    · exact absurd (pc.symm.trans (b.1.trans link)) (by decide +kernel)
    · exact b.2 ⟨_, pc.symm ▸ code_0⟩
  have kept : Library.Back (find.contract model header.caller base own []) machine 0 v t := by
    refine ⟨here, snap.1, sp, fun j hj _ _ => ?_, low_run step, fun q low _ _ => snap.2.2.2.2 q low,
      ⟨nofun, fun E m _ => ⟨⟨t.regs.gpr[0], (), ⟨((), ()), (), (), (), (), ()⟩, []⟩, rfl, rfl, trivial,
        ⟨⟨.inl rfl,trivial⟩,trivial,trivial,trivial,trivial,trivial⟩⟩⟩, nofun, trivial⟩
    rw [snap.2.1]; rfl
  obtain ⟨d,md,u,passed,atU,go,_⟩ := came.2.2.1
  obtain rfl := List.mem_singleton.mp md
  refine ⟨t, ⟨trivial,find,model,.here,⟨.call, by decide, came.2.2.2.1⟩, came.2.2.2.2,
    ⟨kept,nofun⟩,⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩,trivial⟩,
    passed.back (how := .call) (k := 0) (f := find.far base own start) rfl (by decide) ?_ go ret, link ▸ here,snap,?_⟩
  · rw [atU.1]; exact List.mem_cons_self
  · rw [snap.2.1]
    exact (ev.regs.regs 0 (by decide) (by decide)).trans (by decide +kernel)

abbrev newAt := 0x1fd0#64
theorem usable : Usable start newAt 16 := by
  have bb := Platform.Linked.Fp.budget (d := args)
    (Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := stopPC)
      0x100001e4#64 writable_pages_0 0x1fc0 64 (by decide) (by decide) (by decide +kernel) sp_eq)
  have rd : ReadOK start (memory start) newAt 16 0 :=
    Platform.Linked.Fp.readElement (d := args) mapping 0x100001e4#64 0x1fd0 16 0 rfl (by decide +kernel) (by decide +kernel)
  exact ⟨⟨⟨by decide, rd.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, rd.bytes j hj⟩⟩, fun i hi => (bb.slice 1 16 (by decide)).byte i hi⟩

theorem told_make : ∃ _ : Unit, header.ExampleToldLending 1 models_ allowed_ stack_ (fun _ _ => []) load_ := by
  obtain ⟨v, came, walk, ev, same⟩ := comes
  obtain ⟨t, answered, passed, here, snap, arg0⟩ := ret_find came ev
  let h : History := [⟨0,v,t,.none⟩]
  have l : Layout.Placed plan machine (header.code base).pc (header.code base).text (header.code base).width := placed
  let w := initial t
  have zero : (path2.after5 image w).g[0] ≠ 0#64 := by
    change (t.regs.gpr.setIfInBounds 19 _)[0] ≠ _
    simp [arg0]
  obtain ⟨u, moved, atU, snapU, log⟩ := path2.body (img := image) l safe det t (fun _ => False) w
    ((CompareValue.cbzX (path2.after5 image w).g 0 (by decide) rfl).trans (decide_eq_false zero)) t here (startSnap t)
  let b := path2.out image w
  have spB : b.sp = frameBase start := snap.2.2.1.trans (ev.regs.sp.trans (stack_at start))
  have stack : StackGiven (32 + 0) machine start := stack_given
  have row := Library.Site.of (library := [0 + BitVec.ofNat 64 0x10000144]) (target := 0 + BitVec.ofNat 64 0x10000144) (i := 8) l safe (by decide +kernel) ⟨_, called2⟩ List.mem_cons_self stack spB (by decide) (by decide) (by decide)
  obtain ⟨z, ent⟩ := Return.enter (t := b) (scope := fun _ => False) safe det row.row ⟨(Run.refl machine u).toSysRun, atU, ⟨.refl _, snapU.2⟩⟩
  have ez : PathCall.Entry machine (0 + BitVec.ofNat 64 0x10000144) (site image 8) t b z := .ofEntered (u := u) (scope := fun _ => False) (plan := plan)
    ⟨ent.run, ent.log, ent.cursor, ⟨snapU.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have arg16 : z.regs.gpr[0] = 16#64 := by
    refine (ez.regs.regs 0 (by decide) (by decide)).trans ?_
    unfold b; rw [second]; simp
  have walkT := walk.trans snap.1
  have walkZ := walkT.trans ez.snap.1
  have came2 : header.ComesTo models base machine start own 1 make makeModel .call h z := by
    refine ⟨.there .here, by decide +kernel, ⟨0x10000204, List.mem_singleton.mpr rfl, u,
      (noFar (s := start) (own := own) onlyThese).passed passed log, atU, ⟨ent.run, ent.cursor, by rw [ez.regs.link, atU.1]⟩,
      StaysFor.ofWalks walkZ⟩, ⟨ent.cursor, ?_, ?_, ?_⟩, mkOwes arg16⟩
    · show ∃ x, machine.code z.regs.gpr[30] x
      rw [ez.regs.link]; exact row.resume
    · rw [ez.regs.sp]
      exact (StaysFor.ofWalks (P := fun _ => True) walkZ).budget row.stack (fun _ _ => trivial)
    · rw [ez.regs.sp]; exact row.level
  refine ⟨(),base,plan,machine,start,own,guard,held,ready,make,makeModel,.call,h,z,
    ⟨[],16,came2,answered,rfl,nothing,_,[],mkFinds arg16,⟨rfl,.inr ⟨newAt,by decide,rfl⟩⟩,?_,.inl (List.cons_ne_nil _ _)⟩,?_⟩
  · refine ⟨fun a ma => ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp ma
    refine ⟨by decide,by decide,by decide,by decide, Walks.usable walkZ usable fun i hi => ?_, fun q hit => ?_⟩
    · have lo := Library.untagged_at usable.read.low hi
      have hit : Claim.bytes newAt 16 (newAt + BitVec.ofNat 64 i) := ⟨i,hi,rfl⟩
      have outside : ¬ Claim.bytes (below start 32) 32 (newAt + BitVec.ofNat 64 i) := by
        intro miss
        have := lies (a := 8160) (n := 32) (by decide) miss
        have := lies (a := 0x1fd0) (n := 16) (by decide) hit
        omega
      have eq : memory z (newAt + BitVec.ofNat 64 i) = memory start (newAt + BitVec.ofNat 64 i) :=
        (ez.snap.2.2.2.2 _ lo).trans ((snap.2.2.2.2 _ lo).trans (same _ lo outside))
      rw [eq]; exact usable.read.present i hi
    · have b := lies (a := 0x1fd0) (n := 16) (by decide) hit
      have inside : own.bytes [] q := by
        obtain ⟨i,hi,rfl⟩ := hit
        change i < 16 at hi
        exact ⟨16 + i, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + BitVec.ofNat 64 i) (by decide)⟩
      refine ⟨.inl inside, fun e => ?_, heap.reach q inside⟩
      have := lies (a := 0x1fc0) (n := 4) (by decide) e
      omega
  · intro c k suf
    have eq : c :: k = [⟨0,v,t,.none⟩] := suf.eq_of_length (by have hh := suf.length_le; simp [h] at hh ⊢; omega)
    cases eq
    intro a ma b mb
    have ea : some find = some a := ma
    cases ea
    rw [Assumption.lent_one (plus := 0) (minus := 0) (size := 24) (align := 8) rfl t, show arg 64 t 0 = 0x100000000#64 from arg0] at mb
    change b ∈ [(0x100000000#64,24,8)] at mb
    obtain rfl := List.mem_singleton.mp mb
    have rd : ReadOK start (memory start) 0x100000000#64 24 0x10000000100001000#(24 * 8) :=
      Platform.Linked.Fp.readElement (d := args) mapping 0x100001e4#64 0x100000000 24 _ rfl
        (Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)) (by decide +kernel)
    refine ⟨by decide,by decide,by decide,⟨⟨rd.low,fun j hj => walkT.normal (rd.normal j hj)⟩,fun j hj => ?_⟩,fun q hit => ?_⟩
    · have lo := Library.untagged_at rd.low hj
      show (memory t (0x100000000#64 + BitVec.ofNat 64 j)).isSome = true
      rw [show memory t (0x100000000#64 + BitVec.ofNat 64 j) = memory v _ from snap.2.2.2.2 _ lo]
      rw [same _ lo _, rd.bytes j hj]
      · rfl
      · intro hit
        have := lies (a := 8160) (n := 32) (by decide) hit
        change j < 24 at hj
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        omega
    · have big := lies (a := 0x100000000) (n := 24) (by decide) hit
      refine ⟨fun w => ?_, ?_⟩
      · have := lies (a := 0x1fc0) (n := 32) (by decide) w; omega
      · rintro (⟨a, ma, w, l⟩ | ⟨b, mb, _⟩)
        · have ma : a ∈ [(⟨true, below start 32, 32⟩ : Area), ⟨false, box.base start, 16⟩] := ma
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
          rcases ma with rfl | rfl
          · have := lies (a := 8160) (n := 32) (by decide) l; omega
          · cases w
        · cases mb


end OpenDoor.copy_size.Example

namespace OpenDoor.copy_size
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem result : CertifiedJoint header (Choice := Unit) Example.load_ .back
    (fun _ => Example.models_) [] [] Example.allowed_ Example.stack_ 32 none (fun _ => Example.value_) where
  sound := by decide +kernel
  settled := nofun
  fair := fun _ => ⟨⟨fair, Example.possible⟩, ⟨Example.makeFair, Example.possible2⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      rcases ma with rfl | rfl <;> cases e <;> intro f mf <;> cases List.mem_singleton.mp mf <;> decide +kernel
    · intro a ma d md
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      rcases ma with rfl | rfl <;> cases List.mem_singleton.mp md
      · exact ⟨code, List.mem_cons_self .., 4, by decide +kernel, by decide +kernel⟩
      · exact ⟨code, List.mem_cons_self .., 8, by decide +kernel, by decide +kernel⟩
  aligned := Example.aligned_all Example.load_
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 32, show 32 % 16 = 0 by decide⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers := fun k a h p => by
    match k with
    | 0 => cases h; cases p
    | 1 => cases h; cases p
    | k + 2 => cases h
  works := fun _ => works

theorem Example.can_hold : ∃ _ : Unit, Joint.Example header Example.load_ true none none
    Example.models_ Example.moved_ Example.stack_ 32 Example.value_ := result.returns

theorem Example.runs : CertifiedJoint header (Choice := Unit) Example.load_ .back
    (fun _ => Example.models_) [] [] Example.allowed_ Example.stack_ 32 none (fun _ => Example.value_) := result

end OpenDoor.copy_size
end

