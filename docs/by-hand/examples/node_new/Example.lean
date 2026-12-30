/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.node_new.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
/-! One call of `node_new` in which all premises hold together: value 5, the stack below 0x3000, four bytes of the library's own memory at 0x1000 and 64 at 0x1100. In it the HELPER comes to its call of `malloc`. And the whole certificate. -/
noncomputable section
namespace OpenDoor.node_new.Example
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
  if 0x10000870 ≤ i ∧ i < 0x1000088c then wordByte (wordsOf OpenDoor.fresh.listing) (i - 0x10000870) else
  if 0x10000890 ≤ i ∧ i < 0x100008bc then wordByte (wordsOf listing) (i - 0x10000890) else
  if 0x10006ab0 ≤ i ∧ i < 0x10006ab4 then wordByte [0xd65f03c0#32] (i - 0x10006ab0) else 0#8
/-- The two functions, and a `ret` at the assumed one. -/
def sites : List Nat := (List.range 11).map (0x10000890 + 4 * ·) ++ (List.range 7).map (0x10000870 + 4 * ·) ++ [0x10006ab0]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1, 2]

/-- The library's own memory: four bytes for `errno`, 64 bytes for blocks; no blocks handed in. -/
def pool (q : BitVec 64) := Claim.bytes 0x1000#64 4 q ∨ Claim.bytes 0x1100#64 64 q
def own : Own := { bytes := fun _ => pool, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := pool }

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
    have hi_bounds : 0x10000870 ≤ i ∧ i < 0x10006ab4 := by
      have ok : (sites.all fun k => decide (0x10000870 ≤ k ∧ k < 0x10006ab4)) = true := by decide +kernel
      have ok' : ∀ k ∈ sites, 0x10000870 ≤ k ∧ k < 0x10006ab4 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using ok
      exact ok' i hi
    have hpx : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat < 2^56 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hy with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega

abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 5).setIfInBounds 30 home, 0x3000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10000890#64
theorem sp : start.regs.SP_EL0 = 0x3000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc code.text i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem fresh_code : ∀ i < OpenDoor.fresh.listing.count, machine.code (Layout.pc OpenDoor.fresh.code.pc OpenDoor.fresh.code.text i) (OpenDoor.fresh.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc OpenDoor.fresh.code.pc OpenDoor.fresh.code.text) (words := OpenDoor.fresh.listing.words) (count := OpenDoor.fresh.listing.count) (ret := home) (by decide +kernel)
/-- Two codes: which one a text is, is read off its number of instructions. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 11 then code.pc else OpenDoor.fresh.code.pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 11 then code.width else OpenDoor.fresh.code.width
abbrev texts : List Listing.Text := [listing, OpenDoor.fresh.listing]
def plan : AccessPlan := Layout.plan place widths texts
theorem fits_ : Layout.fits place texts = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code 0 :: header.reaches 0) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := texts) (t := listing) fits_ (List.Mem.head _) fn_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := texts) (t := OpenDoor.fresh.listing) fits_ (List.Mem.tail _ (List.Mem.head _)) fresh_code (by decide +kernel)⟩
theorem called : ∃ w, machine.code (0 + BitVec.ofNat 64 0x10006ab0) w := ⟨_, 0x10006ab0, by decide +kernel, BitVec.zero_add _, rfl⟩
theorem entered_ : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x10000890) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000890 by decide +kernel) ▸ h

theorem stack : StackGiven 4656 machine start := by
  have b0 := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000890#64 writable 7632 4656 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨b0.alignBot, b0.alignBits, b0.normal, b0.w16, b0.low, ?_⟩, b0.byte⟩, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  intro q hq
  obtain ⟨y, hy, htag⟩ := b0.inW q hq
  exact ⟨y, .inl hy, htag⟩

def held : header.Held := ⟨(), (), (), (), (), (), ()⟩
theorem areas_ : header.allAreas 0 start () 4656 held = [⟨true, 7632#64, 4656⟩] := rfl

theorem onlyThese : OnlyThese plan (header.code 0 :: header.reaches 0) := by
  intro p x h
  change (if _ then some _ else if _ then some _ else none) = some x at h
  split at h
  · rename_i hc
    exact ⟨code, List.mem_cons_self .., _, hc.1, hc.2⟩
  split at h
  · rename_i hc
    exact ⟨OpenDoor.fresh.code, List.mem_cons_of_mem _ (List.mem_cons_self ..), _, hc.1, hc.2⟩
  · cases h

theorem away : AwayFrom own (header.allAreas 0 start () 4656 held) := by
  rw [areas_]
  intro a ma q ⟨j, hj, e⟩ h
  obtain rfl := List.mem_singleton.mp ma
  rcases h with ⟨i, hi, e2⟩ | ⟨i, hi, e2⟩ <;>
    have eq := congrArg BitVec.toNat (e.symm.trans e2) <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega

theorem clear_code : (0 + BitVec.ofNat 64 0x10006ab0 : BitVec 64) ≠ home ∧ ∀ c ∈ header.allAreas 0 start () 4656 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (0 + BitVec.ofNat 64 0x10006ab0 + BitVec.ofNat 64 i) := by
  refine ⟨by decide, ?_⟩
  rw [show (0 + BitVec.ofNat 64 0x10006ab0 : BitVec 64) = 0x10006ab0#64 by decide, areas_]
  intro c mc i hi ⟨j, hj, e⟩
  obtain rfl := List.mem_singleton.mp mc
  have e := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj
  omega

theorem heap_ : HeapGiven own machine [] :=
  ⟨⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩, nofun, List.nodup_nil, fun q hq => ⟨q, .inr hq, rfl⟩⟩

theorem example_ : Example header .fixed true none none ((), ()) (fun _ _ => True) (fun _ _ => 4656) 4656 value := by
  refine ⟨0, plan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded, safe, Platform.Linked.det checked, entered_, by decide, by decide +kernel,
    ⟨[], .returns ⟨0#64, (), nothing, []⟩, fun _ => rfl, .inl rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, ?_, trivial, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, ?_, ?_, ?_, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a ma _
    obtain rfl := List.mem_singleton.mp ma
    exact ⟨called, clear_code⟩
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · show ApartAll [] (header.allAreas 0 start () 4656 held ++ [])
    rw [areas_]
    intro i j hi hj lt
    have hj1 : j < 1 := hj
    omega
  · show ApartAll (oneRoot [] header.arrays) [(⟨true, below start 4656, 4656⟩ : Area)]
    intro i j hi hj lt
    have hj1 : j < 1 := hj
    omega
  · intro _
    refine ⟨nofun, fun _ => Iff.rfl⟩
  · intro _
    exact ⟨away, fun i hi => .inl ⟨i, hi, rfl⟩⟩
  · intro _
    exact ⟨heap_, onlyThese⟩
  · intro _
    have data : header.argumentAreas start held = [] := rfl
    refine ⟨by rw [data]; simp, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩
    · exact fun a ma => nomatch ma
    · decide
    · simp [Long]

end OpenDoor.node_new.Example

namespace OpenDoor.node_new
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000

/-- The certificate for `node_new` with its helper `fresh`. CONDITIONAL on `malloc`, which only the helper calls. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] (fun _ _ => True) (fun _ _ => 4656) 4656 none (fun _ => value) where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨trivial, trivial⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      obtain rfl := List.mem_singleton.mp ma
      cases e
      intro f mf
      rcases List.mem_cons.mp mf with rfl | mf
      · decide +kernel
      · obtain rfl := List.mem_singleton.mp mf
        decide +kernel
    · intro a ma d md
      obtain rfl := List.mem_singleton.mp ma
      simp only [Assumption.everywhere, malloc, List.append_nil, List.mem_singleton] at md
      subst md
      exact ⟨OpenDoor.fresh.code, List.mem_cons_of_mem _ (List.mem_cons_self ..), 2, by decide, by decide +kernel⟩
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

/-- One ordinary call meets every condition. That the assumption on `malloc` is true in it is not shown. -/
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .fixed true none none ((), ()) (fun _ _ => True) (fun _ _ => 4656) 4656 value := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] (fun _ _ => True) (fun _ _ => 4656) 4656 none (fun _ => value) := result
end OpenDoor.node_new

/-! ## `malloc` can give a block
The certificate would hold, too, if `malloc` always answered NULL. So here is one call in which the helper really comes to its call of `malloc`, and a new block of 16 bytes fits at 0x1100. -/
namespace OpenDoor.node_new.Gives
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Example

theorem ready : header.Ready (fun _ _ => True) (fun _ _ => 4656) [] 0 plan machine start own () held .fixed := by
  refine ⟨⟨rfl, by decide⟩, Example.loaded, safe, Platform.Linked.det checked,
    entered_, by decide, by decide +kernel, nofun, nofun, nofun, ?_, ?_, ?_, trivial,
    by rw [sp]; decide, fun _ => stack, ?_, fun _ => Iff.rfl, away,
    fun i hi => .inl ⟨i, hi, rfl⟩, heap_, onlyThese, nofun, by unfold Header.Distinct; decide⟩
  · intro a ma _
    obtain rfl := List.mem_singleton.mp ma
    exact ⟨called, nofun⟩
  · intro a ma _
    obtain rfl := List.mem_singleton.mp ma
    exact clear_code
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · show ApartAll [] (header.allAreas 0 start () 4656 held ++ [])
    rw [areas_]
    intro i j hi hj lt
    have hj1 : j < 1 := hj
    omega

/-- The state at the call of `malloc`. -/
abbrev inFresh : StateSnap := OpenDoor.fresh.Steps.fresh.path0.out OpenDoor.fresh.image (Return.link (atN 5) (Steps.node_new.path0.out image (initial start)))

/-- From the start through `node_new` into `fresh`, up to the call. -/
theorem arrives : ∃ u, Passed (calls start own) machine start [] u ∧ At machine (atF 2) u ∧ atSnap start inFresh u := by
  obtain ⟨l, lf⟩ := Example.loaded
  have grant := Library.StackGiven.frame (F := 48) (room := 4608) stack (by decide) (by decide)
  have far_ := noFar (own := own) (s := start) onlyThese
  have acc0 := FrameSlots.grantAt grant 16 16 16 (by decide) (by decide) (by decide) (loc0 start)
  have acc2 := FrameSlots.grantAt grant 32 8 8 (by decide) (by decide) (by decide) (loc2 start)
  obtain ⟨u, _, here, snap, log⟩ := Steps.node_new.path0.body (img := image) l safe ready.det start (touch start held []) (initial start)
    (stack_scope [] acc0.1) (FrameSlots.aligned grant 3 (by decide) (FrameSlots.top _ 48)) acc0.2 (stack_scope [] acc2.1) acc2.2 (FrameSlots.aligned grant 1 (by decide) (loc0 start))
    start ready.here (startSnap start)
  obtain ⟨v, ent⟩ := Return.enter (target := atF 0) (t := Steps.node_new.path0.out image (initial start)) (scope := touch start held []) safe ready.det
    (Layout.checkedCall l lf safe (i := 5) (by decide +kernel) (by decide)).1 ⟨(Run.refl machine u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have spB : (Return.link (atN 5) (Steps.node_new.path0.out image (initial start))).sp = low start + BitVec.ofNat 64 16 := (begun start).1
  have accF := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (fresh_low spB)
  obtain ⟨w, _, atM, snapM, logM⟩ := OpenDoor.fresh.Steps.fresh.path0.body (img := OpenDoor.fresh.image) lf safe ready.det start (touch start held []) (Return.link (atN 5) (Steps.node_new.path0.out image (initial start)))
    (stack_scope [] accF.1) (FrameSlots.aligned grant 1 (by decide) spB) accF.2 v ent.cursor ⟨snap.1.trans ent.snap.1, ent.snap.2⟩
  exact ⟨w, far_.passed (far_.passed (far_.passed .start log) ent.log) logM, atM, snapM⟩

/-- There it asks for 16 bytes, and its stack is as `entered` says. -/
theorem there : inFresh.sp = low start + BitVec.ofNat 64 0 ∧ inFresh.g[0] = 16#64 := by
  obtain ⟨spA, regsA, a_0, a_19, effA, fpA, lrA, x19A⟩ := begun start
  have e := entered (own := own) spA regsA a_0 a_19 effA fpA lrA x19A
  exact ⟨e.1.sp, e.2⟩

theorem enter {u : State} {pc target : BitVec 64} {w : StateSnap} {d : Nat}
    (row : Library.Site plan machine targets start pc target 4608 w)
    (here : At machine pc u) (snap : atSnap start w u) :
    ∃ v, Library.Calls machine target u v ∧ PathCall.Entry machine target pc start w v ∧
      Owed machine start (.at_ d) .call target 4608 v := by
  obtain ⟨v, ent⟩ := Return.enter (t := w) (scope := fun _ => False) safe ready.det row.row
    ⟨(Run.refl machine u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry machine target pc start w v := .ofEntered (u := u) (scope := fun _ => False) (plan := plan)
    ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  refine ⟨v, ⟨ent.run, ent.cursor, by rw [link, here.1]⟩, ev,
    ⟨ent.cursor, ?_, ?_, ?_⟩⟩
  · show ∃ x, machine.code v.regs.gpr[30] x
    rw [link]
    exact row.resume
  · rw [ev.regs.sp]
    exact (StaysFor.ofWalks (P := fun _ => True) ev.snap.1).budget row.stack (fun _ _ => trivial)
  · rw [ev.regs.sp]
    exact row.level

/-- The place for the block: 16 bytes at 0x1100, there from the start. -/
theorem available : Usable start 0x1100#64 16 := by
  have rd (i : Nat) (hi : i < 16) : ReadOK start (memory start) (0x1100#64 + BitVec.ofNat 64 i) 1 (0 : BitVec 8) := by
    have all : ∀ i < 16, ReadOK start (memory start) (0x1100#64 + BitVec.ofNat 64 i) 1 (0 : BitVec 8) := by
      intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
        first
        | exact Platform.Linked.readElement (d := args) mapping 0x10000890#64 _ 1 0 rfl (by decide +kernel) (by decide +kernel)
        | omega
    exact all i hi
  have b := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000890#64 writable 4352 7936 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨by decide, fun i hi => ?_⟩, fun i hi => ?_⟩, fun i hi => b.byte i (by omega)⟩
  · have n := (rd i hi).normal 0 (by decide)
    rwa [BitVec.add_zero] at n
  · have b := (rd i hi).bytes 0 (by decide)
    rw [BitVec.add_zero] at b
    exact Option.isSome_iff_exists.mpr ⟨_, b⟩

theorem fits {v : State} (walk : Walks (seeReset start) (seeReset v))
    (same : ∀ i < 16, memory v (0x1100#64 + BitVec.ofNat 64 i) = memory start (0x1100#64 + BitVec.ofNat 64 i)) :
    Fitting machine (own.bytes []) own.errno v 0x1100#64 16 := by
  have incl : ∀ q, Claim.bytes 0x1100#64 16 q → own.bytes [] q := by
    rintro q ⟨i, hi, rfl⟩
    exact .inr ⟨i, by omega, rfl⟩
  refine ⟨by decide, by decide, ?_, incl, ?_, Walks.usable walk available ?_, fun q h => ready.heap.reach q (incl q h)⟩
  · intro a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  · change ∀ q, Claim.bytes 0x1100#64 16 q → ¬ Claim.bytes 0x1000#64 4 q
    rintro q ⟨i, hi, e⟩ ⟨j, hj, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    omega
  · intro i hi
    rw [same i hi]
    exact available.read.present i hi

/-- Nothing in the two functions has touched the place. -/
theorem untouched : ∀ i < 16, inFresh.V (0x1100#64 + BitVec.ofNat 64 i) = memory start (0x1100#64 + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨spA, regsA, a_0, a_19, effA, fpA, lrA, x19A⟩ := begun start
  have locF := fresh_low (b := Return.link (atN 5) (Steps.node_new.path0.out image (initial start))) spA
  have view : inFresh.V = pairAt (Steps.node_new.path0.out image (initial start)).V ((Return.link (atN 5) (Steps.node_new.path0.out image (initial start))).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) (Return.link (atN 5) (Steps.node_new.path0.out image (initial start))).g := rfl
  have eff : Versions.Effect (memory start) inFresh.V (low start) 48 := by rw [view]; exact FrameSlots.effect effA (by decide) (by decide) locF _
  exact Library.outside_frame (room := 4608) eff _ fun hit => away _ List.mem_cons_self _ hit (.inr ⟨i, by omega, rfl⟩)

/-- All that counts about the state at the call. -/
theorem before : ∃ u w, Passed (calls start own) machine start [] u ∧ At machine (atF 2) u ∧ atSnap start w u ∧ w.sp = start.regs.SP_EL0 - BitVec.ofNat 64 48 ∧ w.g[0] = 16#64 ∧
    ∀ i < 16, w.V (0x1100#64 + BitVec.ofNat 64 i) = memory start (0x1100#64 + BitVec.ofNat 64 i) := by
  obtain ⟨u, passed, here, snap⟩ := arrives
  exact ⟨u, inFresh, passed, here, snap, there.1.trans (BitVec.add_zero _), there.2, untouched⟩

/-- The call itself: `v` is the first state in `malloc`. -/
theorem comes : ∃ v, header.ComesTo ((), ()) 0 machine start own 0 malloc () .call [] v ∧ arg 64 v 0 = 16#64 ∧ Fitting machine (own.bytes []) own.errno v 0x1100#64 16 := by
  obtain ⟨u, w, passed, here, snap, spM, x0, still⟩ := before
  have row : Library.Site plan machine targets start (atF 2) 0x10006ab0#64 4608 w :=
    Library.Site.of (library := targets) (target := 0x10006ab0#64) (i := 2) (room := 4608) (F := 48) Example.loaded.2 safe (by decide +kernel) called (by decide) stack spM (by decide) (by decide) (by decide)
  obtain ⟨v, go, ev, owed⟩ := enter (d := 0x10006ab0) row here snap
  have here' : At machine (0 + BitVec.ofNat 64 0x10000878) u := (show atF 2 = 0 + BitVec.ofNat 64 0x10000878 by decide +kernel) ▸ here
  refine ⟨v, ⟨.here, ?_, ⟨0x10000878, List.mem_cons_self .., u, passed, here', go, StaysFor.ofWalks ev.snap.1⟩, owed, ⟨trivial, trivial⟩⟩, (ev.regs.regs 0 (by decide) (by decide)).trans x0, ?_⟩
  · show (0x10006ab0#64 : BitVec 64) ≠ 0#64
    decide
  · exact fits ev.snap.1 fun i hi => (ev.snap.2.2.2.2 _ (Library.untagged_at available.read.low hi)).trans (still i hi)

theorem gives : header.ExampleGives 0 ((), ()) (fun _ _ => True) (fun _ _ => 4656) (fun _ _ => []) .fixed := by
  obtain ⟨v, came, sixteen_, fit⟩ := comes
  have fit' : Fitting machine (own.bytes []) own.errno v 0x1100#64 (Size.of v (.reg 0)) := by
    rw [show Size.of v (.reg 0) = 16 from congrArg BitVec.toNat sixteen_]
    exact fit
  have none_ : header.AsDescribed ((), ()) 0 machine own [] := fun c hc => nomatch hc
  have gave : malloc.outside = .system (.gives (.reg 0) .c) := rfl
  exact ⟨0, plan, machine, start, own, (), held, ready, malloc, (), .call, [], v, .reg 0, .c, 0x1100#64, came, none_, gave, fit'⟩

end OpenDoor.node_new.Gives

namespace OpenDoor.node_new
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint in
/-- Value 5: the helper comes to its call of `malloc` and asks for 16 bytes, and a new block of that size fits. -/
theorem Example.gives_malloc : ∃ _ : Unit, header.ExampleGives 0 ((), ()) (fun _ _ => True) (fun _ _ => 4656) (fun _ _ => []) .fixed := ⟨(), Gives.gives⟩
end OpenDoor.node_new
end
