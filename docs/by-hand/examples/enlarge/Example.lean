/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.enlarge.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimBothTold
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `enlarge` in which all premises hold together. The box stands at 0x100000080; its text is "abc", in a block of 16 bytes at 0x1000000a0 that the caller hands over. The stack ends at 0x100001100. The allocator's own memory is 128 bytes at 0x100000000, `errno` in front.
Then the whole certificate, and a proof that the function comes to its first call of `grow`, where a new block of 64 bytes at 0x100000010 fits. -/
noncomputable section
namespace OpenDoor.enlarge.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open Platform.Linked Steps.enlarge
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The machine -/
abbrev home : BitVec 64 := 0x5000#64
abbrev dataAt : Nat := 0x100000000
def page (i : Nat) : BitVec 8 :=
  if 0x10000140 ≤ i ∧ i < 0x1000017c then (listing.words ((i - 0x10000140) / 4)).extractLsb' (8 * ((i - 0x10000140) % 4)) 8 else
  if 0x10000240 ≤ i ∧ i < 0x10000244 then (0xd65f03c0#32).extractLsb' (8 * (i - 0x10000240)) 8 else
  if i = 0x100000080 then 0xa0 else if i = 0x100000084 then 1 else if i = 0x100000088 then 3 else if i = 0x100000090 then 16 else
  if i = 0x1000000a0 then 97 else if i = 0x1000000a1 then 98 else if i = 0x1000000a2 then 99 else 0
/-- The function, and one `ret` where `grow` begins. -/
def sites : List Nat := (List.range 15).map (0x10000140 + 4 * ·) ++ [0x10000240]
def pages : Mapping := mappingFor sites dataAt [0x100000, 0x100001]
abbrev machine : Env := outputEnv page sites home dataAt 0x1100
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100000080).setIfInBounds 30 home, 0x100001100, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args pages 0x10000140#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem window : pages.outputOK dataAt 0x1300 = true := Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 0x1100 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc code.text i) (listing.words i) :=
  links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem called (i : Nat) (h : i ∈ sites) : ∃ w, machine.code (0 + BitVec.ofNat 64 i) w := ⟨_, i, h, BitVec.zero_add _, rfl⟩
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := initialAt (d := args) (m := pages) (i := 0x10000140) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000140 by decide +kernel) ▸ h
theorem onlyThese : OnlyThese accessPlan [code] := by
  intro p x h
  change (if _ then some _ else none) = some x at h
  split at h
  · rename_i hc
    exact ⟨code, List.mem_cons_self .., _, hc.1, hc.2⟩
  · cases h
theorem sp : start.regs.SP_EL0 = 0x100001100#64 := rfl
theorem x0 : arg 64 start 0 = 0x100000080#64 := by show start.regs.gpr[0] = _; decide +kernel
theorem link : start.regs.gpr[30] = machine.ret := by decide +kernel
theorem below_ : below start 4128 = 0x1000000e0#64 := by rw [below, sp]; decide
theorem budget : ByteBudget machine start 0x100000000 0x1100 :=
  byteBudget (d := args) 0x10000140#64 (m := pages) (first := dataAt) (capacity := 0x1300) window 0x100000000 0x1100 (by decide) (by decide) (by decide +kernel) rfl
theorem stack : StackGiven 4128 machine start := by
  have last := budget.slice 14 4128 (by decide)
  exact ⟨by rw [below_]; exact last, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩

/-! ## The box and its text -/
abbrev textAt : BitVec 64 := 0x1000000a0#64
def chars : List (BitVec 8) := [97, 98, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def held : header.Held := ⟨(fields textAt 3#64 16#64, ()), (chars, ()), (), (), (), (), ()⟩
theorem box24 : ReadOK start (memory start) (BitVec.ofNat 64 0x100000080) 24 (0x0000000000000010000000000000000300000001000000a0#192) :=
  readElement (d := args) pages 0x10000140#64 0x100000080 24 _ rfl (by decide +kernel) (by decide +kernel)
theorem text16 : ReadOK start (memory start) (BitVec.ofNat 64 0x1000000a0) 16 (0x00000000000000000000000000636261#128) :=
  readElement (d := args) pages 0x10000140#64 0x1000000a0 16 _ rfl (by decide +kernel) (by decide +kernel)
theorem word0 : ReadOK start (memory start) (BitVec.ofNat 64 0x100000080) 8 (0x1000000a0#64) := readElement (d := args) pages 0x10000140#64 0x100000080 8 _ rfl (by decide +kernel) (by decide +kernel)
theorem word1 : ReadOK start (memory start) (BitVec.ofNat 64 0x100000088) 8 (3#64) := readElement (d := args) pages 0x10000140#64 0x100000088 8 _ rfl (by decide +kernel) (by decide +kernel)
theorem word2 : ReadOK start (memory start) (BitVec.ofNat 64 0x100000090) 8 (16#64) := readElement (d := args) pages 0x10000140#64 0x100000090 8 _ rfl (by decide +kernel) (by decide +kernel)
theorem fields_ : Holds3 (memory start) (at_ start) held.blocks.1 := by
  rw [show at_ start = 0x100000080#64 from x0]
  refine holds_words.mpr ⟨?_, ?_, ?_⟩
  · exact word0.bytes
  · exact word1.bytes
  · exact word2.bytes
theorem box_ : BlockGiven (box .update) machine start held.blocks.1 := by
  have e : (box .update).base start = 0x100000080#64 := x0
  have b := budget.slice 8 32 (by decide)
  refine ⟨by rw [e]; decide, by rw [e]; decide, by rw [e]; decide, fun _ => ?_, fun _ => ?_⟩
  · rw [e]
    refine ⟨⟨⟨by decide, box24.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, box24.bytes j hj⟩⟩, ?_, ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩⟩
    have f := fields_
    rw [show at_ start = 0x100000080#64 from x0] at f
    exact f
  · rw [e]
    refine ⟨⟨by decide, box24.normal⟩, fun j hj => b.byte j (Nat.lt_of_lt_of_le hj (show 24 ≤ 32 by decide)), fun q hit => b.inW q ?_⟩
    obtain ⟨i, hi, x⟩ := hit
    exact ⟨i, Nat.lt_of_lt_of_le hi (show 24 ≤ 32 by decide), x⟩
theorem place_ : Place.address start old = textAt := by
  show (if arg 64 start 0 = 0 then 0 else number (memory start) (arg 64 start 0 + BitVec.ofNat 64 0) 8) = _
  rw [ite_eq_right (by rw [x0]; decide)]
  exact number_of_view (by rw [x0]; exact word0.bytes)
theorem low_of {a w l : Nat} (ha : a = textAt.toNat) (hw : w = 1) (hl : l = 16) : a + w * l ≤ 2^55 := by
  have at_ : textAt.toNat = 4294967456 := by decide
  subst hw hl
  omega
theorem mod_of {a w : Nat} (hw : w = 1) : a % w = 0 := by subst hw; exact Nat.mod_one a
theorem text_ : ArrayGiven (whole .read) machine start held.arrays.1 := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd rfl h⟩
  · show (if arg 64 start 0 = 0 then 0 else (number (memory start) (arg 64 start 0 + BitVec.ofNat 64 16) 8).toNat) = 16
    rw [ite_eq_right (by rw [x0]; decide), number_of_view (show Versions.wordView (memory start) (arg 64 start 0 + BitVec.ofNat 64 16) 8 16#64 by rw [x0]; exact word2.bytes)]
    rfl
  · exact low_of (congrArg BitVec.toNat place_) rfl rfl
  · exact mod_of rfl
  · show Access.ReadGrant start (Place.address start old) (1 * 16)
    rw [place_]
    exact ⟨⟨by decide, text16.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, text16.bytes j hj⟩⟩
  · show StoreLoop.Words (memory start) (Place.address start old) 1 chars
    rw [place_]
    refine text_words.mpr fun i hi => (text16.bytes i hi).trans ?_
    exact (by decide : ∀ (i : Nat) (hi : i < 16), some ((0x00000000000000000000000000636261#128).extractLsb' (8 * i) 8) = some (chars[i]'hi)) i hi
theorem room_ : allowed (header.seen start) held := ⟨by decide, by decide⟩

/-! ## The areas -/
theorem lies {a n : Nat} {q : BitVec 64} (small : a + n < 2^64) : Claim.bytes (BitVec.ofNat 64 a) n q → a ≤ q.toNat ∧ q.toNat < a + n := by
  rintro ⟨i, hi, rfl⟩
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
abbrev regions (w : Bool) : List Memory.Area := [⟨true, 0x1000000e0#64, 4128⟩, ⟨true, 0x100000080#64, 24⟩, ⟨w, 0x1000000a0#64, 16⟩]
theorem areas_ : header.allAreas 0 start () 4128 held = regions false := by
  show [(⟨true, below start 4128, 4128⟩ : Memory.Area), ⟨true, arg 64 start 0, 24⟩, ⟨false, Place.address start old, 1 * 16⟩] = _
  rw [below_, x0, place_]
theorem apartAll (w : Bool) (meet : List (Nat × Nat × Meet)) : ApartAll meet (regions w) := by
  intro i j hi hj lt
  have hj2 : j < 3 := hj
  have three : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases three with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine .inr (.inl fun k hk => ?_)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hk ⊢
    omega

/-! ## The allocator's memory: 128 bytes, and the block of the text -/
def pool (q : BitVec 64) : Prop := Claim.bytes 0x100000000#64 128 q
def own : Own where
  bytes := fun _ => pool
  errno := 0x100000000#64
  given := fun _ p m => p = textAt ∧ m = 16
  whole := fun q => pool q ∨ Claim.bytes textAt 16 q
  comes := fun _ _ _ _ => False
theorem whole_ {q : BitVec 64} (w : own.whole q) : 0x100000000 ≤ q.toNat ∧ q.toNat < 0x100000080 ∨ 0x1000000a0 ≤ q.toNat ∧ q.toNat < 0x1000000b0 :=
  w.imp (lies (a := 0x100000000) (n := 128) (by decide)) (lies (a := 0x1000000a0) (n := 16) (by decide))
theorem blocks_ : blocks held = [(textAt, 16)] := by decide
theorem starts : own.Starts [(textAt, 16)] := by
  intro q
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨_, List.mem_cons_self, 16, ⟨rfl, rfl⟩, h⟩
  · rintro (h | ⟨b, _, m, ⟨e, rfl⟩, h⟩)
    · exact .inl h
    · rw [e] at h; exact .inr h
theorem heap : HeapGiven own machine [(textAt, 16)] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by decide, fun q w => ⟨q, ⟨?_, ?_⟩, rfl⟩⟩
  · rintro p m ⟨rfl, rfl⟩; exact ⟨by decide, by decide⟩
  · rintro p m k ⟨rfl, rfl⟩ ⟨_, rfl⟩; rfl
  · rintro p m ⟨rfl, rfl⟩ q h l
    have := lies (a := 0x1000000a0) (n := 16) (by decide) h
    have := lies (a := 0x100000000) (n := 128) (by decide) l
    omega
  · rintro p m p' k ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ne; exact absurd rfl ne
  · intro b mb
    obtain rfl := List.mem_singleton.mp mb
    exact ⟨by decide, 16, Nat.le_refl _, by decide, rfl, rfl⟩
  all_goals
    have := whole_ w
    have : dataAt = 0x100000000 := rfl
    omega
theorem away : AwayOr own 4128 start [(textAt, 16)] (header.allAreas 0 start () 4128 held) := by
  rw [areas_]
  refine ⟨?_, ?_⟩
  · intro a ma q hit w
    obtain rfl := List.mem_singleton.mp ma
    rw [below_] at hit
    have := lies (a := 0x1000000e0) (n := 4128) (by decide) hit
    have := whole_ w
    omega
  · intro a ma
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl | rfl
    · refine .inl fun q hit w => ?_
      have := lies (a := 0x1000000e0) (n := 4128) (by decide) hit
      have := whole_ w
      omega
    · refine .inl fun q hit w => ?_
      have := lies (a := 0x100000080) (n := 24) (by decide) hit
      have := whole_ w
      omega
    · exact .inr ⟨_, List.mem_cons_self, fun _ h => h⟩
theorem errno_ (i : Nat) (hi : i < 4) : own.bytes [] (own.errno + BitVec.ofNat 64 i) := ⟨i, by omega, rfl⟩
theorem handed_ : header.handed (handedFrom header handedOver (header.seen start) held) = [(textAt, 16)] := by
  rw [handed_same, blocks_]; rfl

/-! ## The example call -/
theorem given_ : header.given 0 machine start own () held :=
  ⟨nofun, nofun, trivial, trivial, nofun, ⟨box_, trivial⟩, ⟨text_, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
theorem clear_ : (0 + BitVec.ofNat 64 0x10000240 : BitVec 64) ≠ home ∧ ∀ c ∈ header.allAreas 0 start () 4128 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0 + BitVec.ofNat 64 0x10000240 + BitVec.ofNat 64 i) := by
  refine ⟨by decide, ?_⟩
  rw [areas_, show (0 + BitVec.ofNat 64 0x10000240 : BitVec 64) = 0x10000240#64 by decide]
  intro c mc i hi ⟨j, hj, e⟩
  have e := congrArg BitVec.toNat e
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
  rcases mc with rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj <;> omega
/-- The caller hands over the block that holds the text. -/
theorem hands : ∀ e ∈ handedOver, e.handed header (header.seen start) held ≠ [] := by
  intro e me none_
  cases List.mem_singleton.mp me
  have all := (handed_same (header.seen start) held).trans blocks_
  have empty : handedFrom header handedOver (header.seen start) held = [] := (List.append_nil _).trans none_
  rw [empty] at all
  exact nomatch all
theorem shown : Joint.Example header .fixed true none none (growModel, ()) (fun x m => allowed x m ∧ ∀ e ∈ handedOver, e.handed header x m ≠ []) (fun _ _ => 4128) 4128 value (handedFrom header handedOver) := by
  refine ⟨0, accessPlan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, det checked, entered, by decide, link,
    ⟨[], _, fun _ => rfl, .inl rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, given_, ⟨room_, hands⟩, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, ?_, ?_, ?_, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a m _
    cases List.mem_singleton.mp m
    exact ⟨called 0x10000240 (by decide +kernel), clear_⟩
  · show ApartAll [] (header.allAreas 0 start () 4128 held ++ [])
    rw [areas_]; exact apartAll _ _
  · show ApartAll (oneRoot header.blocks header.arrays) [(⟨true, below start 4128, 4128⟩ : Memory.Area), ⟨true, arg 64 start 0, 24⟩, ⟨true, Place.address start old, 1 * 16⟩]
    rw [below_, x0, place_]; exact apartAll _ _
  · intro _
    rw [handed_]
    exact ⟨nofun, starts⟩
  · intro _
    rw [handed_]
    exact ⟨away, errno_⟩
  · intro _
    rw [handed_]
    exact ⟨heap, onlyThese⟩
  · intro _
    have data : header.argumentAreas start held = [⟨true, 0x100000080#64, 24⟩, ⟨false, 0x1000000a0#64, 16⟩] := by
      show [(⟨true, arg 64 start 0, 24⟩ : Memory.Area), ⟨false, Place.address start old, 1 * 16⟩] = _
      rw [x0, place_]
    refine ⟨by rw [data]; simp, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩
    · show ∀ a ∈ header.argumentAreas start held, 2^32 ≤ a.start.toNat
      rw [data]; simp
    · show ((header.argumentAreas start held).map (·.size)).sum < 2^32
      rw [data]; decide
    · exact ⟨fun _ => by decide, trivial⟩

/-! ## The first call of `grow`: a new block of 64 bytes fits -/
theorem from_ : Start own machine start held := by
  refine start_of box_ text_ room_ ?_ ?_ ?_ ?_ stack
  · rw [blocks_]; exact heap
  · rw [blocks_]; exact starts
  · rw [blocks_]; exact away
  · show ApartAll [] (header.allAreas 0 start () 4128 held ++ [])
    rw [areas_]; exact apartAll _ _
theorem call : Joint.Example header .fixed true none none (growModel, ()) allowed (fun _ _ => 4128) 4128 value (handedFrom header handedOver) := Joint.Example.weaken (fun _ _ x => x.1) shown
/-- The function comes to its first call, with everything that it owes there. -/
theorem comes : ∃ v, header.ComesTo (growModel, ()) 0 machine start own 0 grow growModel .call [] v ∧ PathCall.Entry machine (0x10000240) (site image 5) start (entryOut start) v := by
  have l : Layout.Placed accessPlan machine image.enlargePC listing width := loaded fn_code
  have grant := Library.StackGiven.frame (show StackGiven (32 + 4096) machine start from stack) (by decide) (by decide)
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 start)
  have a3 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) (loc3 start)
  obtain ⟨u, _, here, snap, log⟩ := path0.body (img := image) l safe (det checked) start (touch start held []) (initial start) (stack_scope from_ [] a0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) a0.2
    (stack_scope from_ [] a3.1) a3.2 (FrameSlots.aligned grant 0 (by decide) (loc0 start)) start entered (startSnap start)
  have row := Library.Site.of (library := [0x10000240]) (target := 0x10000240) (i := 5) l safe (by decide +kernel) (called 0x10000240 (by decide +kernel)) List.mem_cons_self (show StackGiven (32 + 4096) machine start from stack) (stack_at start) (by decide) (by decide) (by decide)
  obtain ⟨v, ent⟩ := Return.enter (t := entryOut start) (scope := fun _ => False) safe (det checked) row.row ⟨(Run.refl machine u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry machine 0x10000240 (site image 5) start (entryOut start) v := .ofEntered (u := u) (scope := fun _ => False) (plan := accessPlan)
    ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = site image 5 + 4#64 := by
    rw [ent.snap.2.1, Return.link_lr]
    exact congrArg (· + 4#64) (show Layout.pc image.enlargePC listing 5 = site image 5 by decide +kernel)
  have stay : StaysFor own.leaves start v := .ofWalks ev.snap.1
  refine ⟨v, ⟨.here, by show (0x10000240 : BitVec 64) ≠ 0#64; decide, ⟨0x10000154, by decide, u, (noFar (own := own) (s := start) onlyThese).passed .start log, ?_, ⟨ent.run, ent.cursor, by rw [link, here.1]⟩, stay⟩, ⟨ent.cursor, ?_, ?_, ?_⟩, ?_⟩, ev⟩
  · have at5 : site image 5 = 0 + BitVec.ofNat 64 0x10000154 := by decide +kernel
    rw [← at5]; exact here
  · show ∃ x, machine.code v.regs.gpr[30] x
    rw [link]; exact row.resume
  · rw [ev.regs.sp]
    exact (StaysFor.ofWalks (P := fun _ => True) ev.snap.1).budget row.stack (fun _ _ => trivial)
  · rw [ev.regs.sp]; exact row.level
  · have regs := entry_regs start
    exact entry_owes from_.ground (.ofWalks (.refl _)) from_.now regs.1 regs.2.1 ⟨from_.short, by decide⟩ ev
abbrev newAt : BitVec 64 := 0x100000010#64
theorem usable : Usable start newAt 64 := by
  have rd : ReadOK start (memory start) (BitVec.ofNat 64 0x100000010) 64 0 := readElement (d := args) pages 0x10000140#64 0x100000010 64 0 rfl (by decide +kernel) (by decide +kernel)
  exact ⟨⟨⟨by decide, rd.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, rd.bytes j hj⟩⟩, fun i hi => (budget.slice 1 64 (by decide)).byte i hi⟩
theorem ready : header.Ready allowed (fun _ _ => 4128) (header.handed (handedFrom header handedOver (header.seen start) held)) 0 accessPlan machine start own () held .fixed := by
  rw [handed_]
  refine ⟨⟨rfl, by decide⟩, loaded fn_code, safe, det checked, entered, by decide, link, nofun, nofun, nofun, ?_, ?_, given_, room_, by rw [sp]; decide, fun _ => stack, ?_, starts, away, errno_, heap, onlyThese, nofun, by unfold Header.Distinct; decide⟩
  · intro a m _
    cases List.mem_singleton.mp m
    exact ⟨called 0x10000240 (by decide +kernel), nofun⟩
  · intro a m _
    cases List.mem_singleton.mp m
    exact clear_
  · show ApartAll [] (header.allAreas 0 start () 4128 held ++ [])
    rw [areas_]; exact apartAll _ _
theorem deals : header.ExampleTold 0 (growModel, ()) allowed (fun _ _ => 4128) (handedFrom header handedOver) .fixed := by
  obtain ⟨v, came, ev⟩ := comes
  have regs := entry_regs start
  have finds := entry_finds from_.ground (.ofWalks (.refl _)) from_.now regs.1 regs.2.1 ev ⟨from_.short, by decide⟩
  have size : (seen growSays.floats v).x 1 = 64#64 := entry_size regs.2.1 ev
  have length : (filled (held.arrays.1.take (lenOf held.blocks.1).toNat) ((seen growSays.floats v).x 1).toNat).length = 64 := by rw [size]; exact filled_length from_.short
  refine ⟨0, accessPlan, machine, start, own, (), held, ready, grow, growModel, .call, [], v, [old], 16, came, trivial, rfl, _, _, _, finds, .inr ⟨newAt, by decide, rfl, rfl⟩, ?_, .inl (List.cons_ne_nil _ _)⟩
  refine ⟨fun b mb => ?_, List.pairwise_singleton _ _⟩
  obtain rfl := List.mem_singleton.mp mb
  show newAt ≠ 0#64 ∧ 1 ≤ (filled _ _).length ∧ newAt.toNat + (filled _ _).length ≤ 2^55 ∧ newAt.toNat % 16 = 0 ∧ Usable v newAt (filled _ _).length ∧ ∀ q, Claim.bytes newAt (filled _ _).length q → _
  rw [length]
  refine ⟨by decide, by decide, by decide, by decide, Walks.usable ev.snap.1 usable fun i hi => ?_, fun q hit => ?_⟩
  · have lo := Library.untagged_at usable.read.low hi
    have there : Claim.bytes newAt 64 (newAt + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
    have eq : memory v (newAt + BitVec.ofNat 64 i) = memory start (newAt + BitVec.ofNat 64 i) := by
      refine (entry_view ev _ lo).trans (Library.outside_frame (room := 4096) (entry_memory start).2 _ fun hit => ?_)
      have hit : Claim.bytes (below start 4128) 4128 (newAt + BitVec.ofNat 64 i) := hit
      rw [below_] at hit
      have := lies (a := 0x1000000e0) (n := 4128) (by decide) hit
      have := lies (a := 0x100000010) (n := 64) (by decide) there
      omega
    rw [eq]; exact usable.read.present i hi
  · have b := lies (a := 0x100000010) (n := 64) (by decide) hit
    have inside : pool q := by
      obtain ⟨i, hi, rfl⟩ := hit
      exact ⟨16 + i, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact congrArg (· + BitVec.ofNat 64 i) (by decide)⟩
    refine ⟨.inl inside, fun e => ?_, heap.reach q (.inl inside)⟩
    have := lies (a := 0x100000000) (n := 4) (by decide) e
    omega
/-! ## The description of `grow` is no contradiction -/
theorem possible : grow.says.Possible grow.room header.library growModel := by
  obtain ⟨v, came, _⟩ := comes
  exact ⟨0, own, [], machine, v, ⟨rfl, by decide⟩, came.2.2.2.2.1⟩
theorem all64 (x : BitVec 64) : x.extractLsb' 0 64 = x := by simp
theorem fair : grow.says.Fair growModel := by
  refine ⟨nofun, fun c m ok => ⟨⟨_, _, .inl ⟨rfl, rfl⟩, rfl⟩, fun out gone h => ?_⟩, fun c c' m m' args _ blk arr _ _ _ => ?_⟩
  · have fine (b : Fields) : Valid (box .update).parts b := ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨p, nz, rfl, rfl⟩
    · exact ⟨⟨fun _ => rfl, trivial⟩, ⟨fine _, trivial⟩, ⟨trivial, trivial⟩, List.nodup_nil, nofun, nofun⟩
    · refine ⟨⟨fun _ => rfl, trivial⟩, ⟨fine _, trivial⟩, ⟨trivial, trivial⟩, ?_, fun x mx => ?_, fun f mf => ?_⟩
      · unfold OpenDoor.enlarge.held; split
        · exact List.nodup_nil
        · exact List.pairwise_singleton _ _
      · obtain ⟨some, rfl⟩ := held_mem mx
        exact ⟨some, old, List.mem_cons_self, congrArg Option.some (BitVec.setWidth_eq _)⟩
      · rw [List.mem_singleton.mp mf]
        intro e
        have e := congrArg List.length e
        have pos : 0 < (c.x 1).toNat := ok.2
        have more : ∀ (xs : List (BitVec 8)) (n : Nat), n ≤ (filled xs n).length := fun xs n => by simp [filled]; omega
        exact absurd e (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le pos (more _ _)))
  · have n : c.x 1 = c'.x 1 := (all64 _).symm.trans ((args.1 ⟨1, 0, 64, []⟩ (List.mem_singleton_self _)).trans (all64 _))
    have b : m.blocks.1 = m'.blocks.1 := blk.1
    have a : m.arrays.1 = m'.arrays.1 := arr.1
    constructor
    · funext out gone
      simp only [growModel, n, b, a]
    · show ((lenOf m.blocks.1).toNat ≤ (c.x 1).toNat ∧ 0 < (c.x 1).toNat) = ((lenOf m'.blocks.1).toNat ≤ (c'.x 1).toNat ∧ 0 < (c'.x 1).toNat)
      rw [n, b]
end OpenDoor.enlarge.Example

namespace OpenDoor.enlarge
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
theorem header_sound : header.sound 4128 = true := by decide +kernel
/-- THE STATEMENT and its certificate. CONDITIONAL on `grow`: what it does is assumed, not proved. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => (growModel, ())) [] [] allowed (fun _ _ => 4128) 4128 none (fun _ => value) (handedFrom header handedOver) where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨Example.fair, Example.possible⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a m d e
      cases List.mem_singleton.mp m
      cases e
      intro f mf
      cases List.mem_singleton.mp mf
      decide +kernel
    · intro a m d md
      cases List.mem_singleton.mp m
      simp only [Assumption.everywhere, grow, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at md
      rcases md with rfl | rfl
      · exact ⟨code, List.mem_cons_self .., 5, by decide, by decide +kernel⟩
      · exact ⟨code, List.mem_cons_self .., 9, by decide, by decide +kernel⟩
  aligned := by show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true; decide +kernel
  byArguments := by decide +kernel
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.call⟩
  leaves i := i.elim0
  pointers k a h p := by
    match k, h with
    | 0, h => cases h; cases p
    | k + 1, h => cases h
  works _ := works
/-- One ordinary call meets every condition. That a real `grow` does what is assumed is not shown. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => (growModel, ())) [] [] allowed (fun _ _ => 4128) 4128 none (fun _ => value) (handedFrom header handedOver) := result
/-- There is an allowed call in which the caller hands over a block. -/
theorem Example.hands_0 : ∃ _ : Unit, ExampleShows header .fixed (growModel, ()) allowed (fun _ _ => 4128) 4128 value (handedFrom header handedOver) (.computed { pointer := old, size := { each := some (1, .field ⟨.reg 0, 16, 8⟩) } }) :=
  ⟨(), Joint.Example.shows (l := handedOver) Example.shown _ (List.mem_singleton_self _)⟩
/-- The function comes to its first call of `grow` and asks for 64 bytes, and there an answer with a new block of that size fits. -/
theorem Example.told_grow : ∃ _ : Unit, header.ExampleTold 0 (growModel, ()) allowed (fun _ _ => 4128) (handedFrom header handedOver) .fixed := ⟨(), Example.deals⟩
end OpenDoor.enlarge
end
