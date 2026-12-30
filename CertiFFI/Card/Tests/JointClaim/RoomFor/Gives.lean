/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.RoomFor.Example
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
/-! The certificate of `room_for` would hold, too, if `malloc` always answered NULL. So here is one call in which the function really comes to its call of `malloc`: the text is "abcd", five bytes are asked for, and a new block of five bytes at 0x1100 fits.
On the way: `room_for` calls `size`, `size` calls `strlen`, ends with a jump to `plus_one`, and that returns into `room_for`. -/
noncomputable section
namespace CertiFFI.Card.Tests.RoomFor.Gives
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged TagEq)
open Example (page sites mapping writable checked home baseEnv baseSafe tagEq_low args start held text address sp areas_ apart onlyThese called plan)
set_option autoImplicit false
set_option maxRecDepth 20000

/-- What the library may use: `errno` at 0x1000 and 64 bytes at 0x1100, out of which `malloc` can take a block. -/
def pool (q : BitVec 64) := Claim.bytes 0x1000#64 4 q ∨ Claim.bytes 0x1100#64 64 q
def own : Own :=
  { bytes := fun _ => pool
    errno := 0x1000#64
    given := fun _ _ _ => False
    comes := fun _ _ _ _ => False
    whole := pool }
abbrev machine : Env := { baseEnv with writes := fun q => baseEnv.writes q ∨ own.whole q }

theorem safe : machine.Safe := by
  refine ⟨baseSafe.region, baseSafe.miss, baseSafe.low, ?_⟩
  intro p w hp j hj ⟨y, hy, htag⟩
  rcases hy with hy | hy
  · exact baseSafe.clear p w hp j hj ⟨y, hy, htag⟩
  · rcases hp with ⟨i, hi, rfl, _⟩
    have hi_bounds : 0x10000830 ≤ i ∧ i < 0x10000898 := by
      have ok : (sites.all fun k => decide (0x10000830 ≤ k ∧ k < 0x10000898)) = true := by decide +kernel
      have ok' : ∀ k ∈ sites, 0x10000830 ≤ k ∧ k < 0x10000898 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using ok
      exact ok' i hi
    have hpx : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat < 2^56 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hy with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega

theorem det : CodeDet machine.code := Platform.Linked.det checked

theorem stack : StackGiven 4640 machine start := by
  have b0 := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000830#64 writable 7648 4640 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨b0.alignBot, b0.alignBits, b0.normal, b0.w16, b0.low, ?_⟩, b0.byte⟩, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  intro q hq
  obtain ⟨y, hy, htag⟩ := b0.inW q hq
  exact ⟨y, .inl hy, htag⟩

theorem away : AwayFrom own (header.allAreas 0 start () 4640 held) := by
  rw [areas_]
  intro a ma q ⟨j, hj, e⟩ h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
  rcases h with ⟨i, hi, e2⟩ | ⟨i, hi, e2⟩ <;>
    have eq := congrArg BitVec.toNat (e.symm.trans e2) <;>
    rcases ma with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega

theorem lr : Steps.room_for.Loaded image plan machine :=
  Layout.placed (base := Example.place) (width := Example.widths) (ts := Example.texts) (t := listing) Example.fits (List.Mem.head _) Example.fn_code (by decide +kernel)
theorem ls : Size.Steps.size.Loaded Size.image plan machine :=
  Layout.placed (base := Example.place) (width := Example.widths) (ts := Example.texts) (t := Size.listing) Example.fits (List.Mem.tail _ (List.Mem.head _)) Example.size_code (by decide +kernel)
theorem lp : PlusOne.Steps.plus_one.Loaded PlusOne.image plan machine :=
  Layout.placed (base := Example.place) (width := Example.widths) (ts := Example.texts) (t := PlusOne.listing) Example.fits (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) Example.plus_code (by decide +kernel)

theorem clear_code (pc : BitVec 64) (lo : 0x10000890 ≤ pc.toNat) (hi : pc.toNat ≤ 0x10000894) :
    pc ≠ home ∧ ∀ c ∈ header.allAreas 0 start () 4640 held ++ [], ∀ i < 4, ¬ Claim.bytes c.start c.size (pc + BitVec.ofNat 64 i) := by
  rw [areas_]
  constructor
  · intro eq
    rw [eq] at lo
    exact absurd lo (by decide)
  · intro c mc i hi4 ⟨j, hj, e⟩
    have eq := congrArg BitVec.toNat e
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega

theorem ready : header.Ready allowed (fun _ _ => 4640) [] 0 plan machine start own () held .fixed := by
  refine ⟨⟨rfl, by decide⟩, ⟨lr, ls, lp⟩, safe, det,
    Example.entered, by decide, by decide +kernel, nofun, nofun, nofun, ?_, ?_, ?_, ?_,
    by rw [sp]; decide, fun _ => stack, ?_, fun _ => Iff.rfl, away,
    fun i hi => .inl ⟨i, hi, rfl⟩,
    ⟨⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩,
      nofun, List.nodup_nil, fun q hq => ⟨q, .inr hq, rfl⟩⟩,
    onlyThese, nofun, by unfold Header.Distinct; decide⟩
  · intro a ma _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl
    · exact ⟨called 0x10000890 (by decide +kernel), nofun⟩
    · exact ⟨called 0x10000894 (by decide +kernel), nofun⟩
  · intro a ma _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl
    · exact clear_code 0x10000890#64 (by decide) (by decide)
    · exact clear_code 0x10000894#64 (by decide) (by decide)
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial,
      ⟨⟨Example.given.count, Example.given.low, Example.given.aligned, Example.given.read, fun h => absurd rfl h⟩, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  · show arg 64 start 0 ≠ 0#64
    rw [address]; decide
  · show ApartAll [] (header.allAreas 0 start () 4640 held ++ [])
    rw [areas_]
    intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact .inr (.inl apart)

/-- The five bytes at 0x1100 can be used at the start. -/
theorem available : Usable start 0x1100#64 5 := by
  have rd : ReadOK start (memory start) 0x1100#64 5 0 :=
    Platform.Linked.readElement (d := args) mapping 0x10000830#64 4352 5 0 rfl (by decide +kernel) (by decide +kernel)
  have b := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites)
    (ret := home) 0x10000830#64 writable 4352 7936 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨rd.low, rd.normal⟩, ?_⟩, fun i hi => b.byte i (by omega)⟩
  intro i hi
  change (memory start (0x1100#64 + BitVec.ofNat 64 i)).isSome = true
  rw [rd.bytes i hi]
  rfl

theorem block_fits {v : State} (walk : Walks (seeReset start) (seeReset v))
    (same : ∀ i < 5, memory v (0x1100#64 + BitVec.ofNat 64 i) = memory start (0x1100#64 + BitVec.ofNat 64 i)) :
    Fitting machine (own.bytes []) own.errno v 0x1100#64 5 := by
  have incl : ∀ q, Claim.bytes 0x1100#64 5 q → own.bytes [] q := by
    rintro q ⟨i, hi, rfl⟩
    exact .inr ⟨i, by omega, rfl⟩
  refine ⟨by decide, by decide, ?_, incl, ?_, Walks.usable walk available ?_, fun q h => ready.heap.reach q (incl q h)⟩
  · intro a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  · change ∀ q, Claim.bytes 0x1100#64 5 q → ¬ Claim.bytes 0x1000#64 4 q
    rintro q ⟨i, hi, e⟩ ⟨j, hj, f⟩
    have eq := congrArg BitVec.toNat (e.symm.trans f)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    omega
  · intro i hi
    rw [same i hi]
    exact available.read.present i hi

/-! ## The way -/

theorem far_ : NoFar plan (calls start own) := noFar onlyThese

/-- The run has come to `pc`, and `w` describes the state there. -/
def Here (h : History) (pc : BitVec 64) (w : StateSnap) : Prop :=
  ∃ u, Passed (calls start own) machine start h u ∧ At machine pc u ∧ atSnap start w u

theorem Here.path {h : History} {pc next : BitVec 64} {w z : StateSnap} {n : Nat} {scope : BitVec 64 → Prop} (x : Here h pc w)
    (p : RecordedContractN plan machine scope n pc next (atSnap start w) (atSnap start z)) : Here h next z := by
  obtain ⟨u, passed, here, snap⟩ := x
  obtain ⟨t, _, there, after, log⟩ := p u here snap
  exact ⟨t, far_.passed passed log, there, after⟩

/-- One step between known functions. -/
theorem Here.step {h : History} {pc next : BitVec 64} {w z : StateSnap} {r : Listing.Op × Nat} (x : Here h pc w) (row : plan pc = some r)
    (p : ∀ u, At machine pc u → atSnap start w u → ∃ t, Run machine 1 u t ∧ At machine next t ∧ atSnap start z t) : Here h next z := by
  obtain ⟨u, passed, here, snap⟩ := x
  obtain ⟨t, moved, there, after⟩ := p u here snap
  exact ⟨t, passed.step here.1 (far_.away row) (Library.quiet moved), there, after⟩

theorem grant : ByteBudget machine start (low start) 32 :=
  Library.StackGiven.frame (show StackGiven (32 + 4608) machine start from stack) (by decide) (by decide)

abbrev a : StateSnap := Steps.room_for.path0.out image (initial start)
abbrev b : StateSnap := Return.link (at_ 2) a
abbrev c : StateSnap := Size.Steps.size.path0.out Size.image b

theorem sp0 : (initial start).sp = low start + BitVec.ofNat 64 32 := FrameSlots.top _ _
theorem loc0 : (initial start).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = low start + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
theorem effA : Versions.Effect (memory start) a.V (low start) 32 := push_effect (w := initial start) (fun _ _ => rfl) (by decide) loc0

theorem first : Here [] (at_ 2) a := by
  have acc := FrameSlots.grantAt grant 16 16 16 (by decide) (by decide) (by decide) loc0
  exact Here.path ⟨start, .start, ready.here, startSnap start⟩ (Steps.room_for.path0.body (img := image) lr safe det start _ (initial start)
    (stack_scope (m := held) [] acc.1) (FrameSlots.aligned grant 2 (by decide) sp0) acc.2)

theorem into_size : Here [] (sizeAt 0) b := by
  refine first.step (lr.planAt 2 (by decide)) fun u here snap => ?_
  obtain ⟨v, ent⟩ := Return.enter (scope := fun _ => False) safe det (Layout.checkedCall lr ls safe (i := 2) (by decide +kernel) (by decide)).1 ⟨(Run.refl machine u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  exact ⟨v, ent.run, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩⟩

theorem spB : b.sp = low start + BitVec.ofNat 64 16 := loc0
theorem loc1 : b.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = low start + BitVec.ofNat 64 0 := FrameSlots.move spB (by decide +kernel)
theorem effC : Versions.Effect (memory start) c.V (low start) 32 := push_effect (w := b) effA (by decide) loc1
theorem spC : c.sp = start.regs.SP_EL0 - BitVec.ofNat 64 32 := (show c.sp = _ from loc1).trans (BitVec.add_zero _)

theorem to_strlen : Here [] (sizeAt 2) c := by
  have acc := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
  exact into_size.path (Size.Steps.size.path0.body (img := Size.image) ls safe det start _ b
    (stack_scope (m := held) [] acc.1) (FrameSlots.aligned grant 1 (by decide) spB) acc.2)

theorem regsA (j : Nat) (hj : j < 31) (ne : j ≠ 29) : a.g[j] = start.regs.gpr[j] := by
  change (start.regs.gpr.setIfInBounds 29 _)[j] = _
  exact Vector.getElem_setIfInBounds_ne _ (by omega)
theorem regsC (j : Nat) (hj : j < 31) (ne : j ≠ 29) : c.g[j] = b.g[j] := by
  have before : (Size.Steps.size.path0.after0 Size.image b).g = b.g := by unfold Size.Steps.size.path0.after0 ByteAccess.savePair; rfl
  unfold c Size.Steps.size.path0.out Size.Steps.size.path0.after1
  rw [before]
  exact Vector.getElem_setIfInBounds_ne hj (by omega)
theorem x0C : c.g[0] = srcPtr start :=
  (regsC 0 (by decide) (by decide)).trans ((Return.link_arg (at_ 2) a ⟨0, by decide⟩ (by decide)).trans (regsA 0 (by decide) (by decide)))
theorem lrB : b.g[30] = at_ 3 := (Return.link_lr (at_ 2) a).trans (by decide +kernel)
theorem slots : Saved.Spill c.V (low start + BitVec.ofNat 64 0) 8 b.g[29] ∧ Saved.Spill c.V (low start + BitVec.ofNat 64 8) 8 (at_ 3) := by
  have p := push (w := b) loc1
  exact ⟨p.1, lrB ▸ p.2⟩

theorem enter {u : State} {pc target : BitVec 64} {w : StateSnap} {d room : Nat}
    (row : Library.Site plan machine targets start pc target room w)
    (here : At machine pc u) (snap : atSnap start w u) :
    ∃ v, Library.Calls machine target u v ∧ PathCall.Entry machine target pc start w v ∧ Owed machine start (.at_ d) .call target room v := by
  obtain ⟨v, ent⟩ := Return.enter (t := w) (scope := fun _ => False) safe det row.row ⟨(Run.refl machine u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry machine target pc start w v := .ofEntered (u := u) (scope := fun _ => False) (plan := plan)
    ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  refine ⟨v, ⟨ent.run, ent.cursor, by rw [link, here.1]⟩, ev, ⟨ent.cursor, ?_, ?_, ?_⟩⟩
  · show ∃ x, machine.code v.regs.gpr[30] x
    rw [link]
    exact row.resume
  · rw [ev.regs.sp]
    exact (StaysFor.ofWalks (P := fun _ => True) ev.snap.1).budget row.stack (fun _ _ => trivial)
  · rw [ev.regs.sp]
    exact row.level

/-! ### `strlen` in this example: `mov x0, #4; ret` -/

/-- A one-step path has just one state to check before the end. -/
theorem single {E : Env} {s t : State} {avoid : State → Prop} (r : Run E 1 s t) (h : ¬ avoid s) : Library.Way avoid 1 s t := by
  intro main k
  obtain ⟨xs, ks, os, path, len, _⟩ := r.path main k
  refine ⟨xs, ks, os, path, len, ?_⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
  intro y hy
  cases List.mem_singleton.mp hy
  cases path with
  | cons pre _ _ => rw [pre]; exact h

theorem mov : machine.code 0x10000890#64 0xd2800080#32 := ⟨0x10000890, by decide +kernel, rfl, by decide +kernel⟩
theorem ret : machine.code 0x10000894#64 0xd65f03c0#32 := ⟨0x10000894, by decide +kernel, rfl, by decide +kernel⟩

theorem stub {v : State} (here : At machine 0x10000890#64 v) (link : v.regs.gpr[30] = 0x1000086c#64) :
    ∃ t, Joint.Returns .quiet machine v t .none own [] ∧ At machine 0x1000086c#64 t ∧
      atState v (v.regs.gpr.setIfInBounds 0 4#64) v.regs.SP_EL0 none (memory v) t ∧ Library.LowFloats v t := by
  have resume : machine.code 0x1000086c#64 (Size.listing.words 3) := Example.size_code 3 (by decide)
  have step := stepMovzTimed safe det (s₀ := v) (g := v.regs.gpr) (sp := v.regs.SP_EL0) (fl := none) (V := memory v) ⟨1, 0, 4, 0⟩ mov ret
    (continues_of_ok (by decide +kernel)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨u, _, r1, mid, m⟩ := step v here ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩
  have val : IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1,0,4,0⟩ v.regs.gpr = 4#64 := by
    change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1,0,4,0⟩ (Vector.replicate 31 0) = 4#64
    decide +kernel
  rw [val] at m
  change atState v (v.regs.gpr.setIfInBounds 0 4#64) v.regs.SP_EL0 none (memory v) u at m
  have step' := stepRetTimed safe det (s₀ := v) (g := v.regs.gpr.setIfInBounds 0 4#64) (sp := v.regs.SP_EL0) (fl := none) (V := memory v) ⟨30⟩ ret resume
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide) (by decide) (by simp [link])
  obtain ⟨t, _, r2, last, st⟩ := step' u mid m
  refine ⟨t, ⟨⟨⟨last.1.trans link.symm, st.2.2.1⟩, 2, Library.Way.append (single r1 ?_) (single r2 ?_)⟩, rfl⟩, last, st, low_run (r1.append r2)⟩
  · rintro (h | h)
    · have e := h.1
      rw [here.1, link] at e
      contradiction
    · exact Nat.lt_irrefl _ h.1
  · rintro (h | h)
    · have e := h.1
      rw [mid.1, link] at e
      contradiction
    · have lt := h.1
      rw [m.2.2.1] at lt
      exact Nat.lt_irrefl _ lt

theorem source {v : State} (ev : PathCall.Entry machine 0x10000890#64 (sizeAt 2) start c v) :
    ∃ xs : List (BitVec 8), xs.length = 4 ∧ Library.C.NoZero xs ∧ Library.C.Lent (own.bytes []) 4608 v v.regs.gpr[0] (xs ++ [0#8]) := by
  have clear : ∀ i < text.length, ¬ Library.Stack (32 + 4608) start (srcPtr start + BitVec.ofNat 64 i) := by
    unfold srcPtr
    rw [address]
    intro i hi
    change i < 5 at hi
    change ¬ InFootX 7648#64 4640 _
    rintro ⟨j, hj, e⟩
    have eq := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    omega
  have far : ∀ i < text.length, ¬ own.whole (srcPtr start + BitVec.ofNat 64 i) :=
    fun i hi => away _ (List.mem_cons_of_mem _ List.mem_cons_self) _ ⟨i, hi, rfl⟩
  obtain ⟨xs, cut, nz, lent⟩ := text_lent Example.given (by rw [address]; decide) clear far
  have len := congrArg List.length cut
  rw [List.length_append] at len
  change 5 = xs.length + 1 at len
  have src := source_after_heap (own := own) (h := []) lent (.ofWalks (.refl _)) spC
    (fun q _ _ _ => Library.outside_frame (room := 4608) effC q) (fun _ h => h)
  refine ⟨xs, by omega, nz, ?_⟩
  rw [(ev.regs.regs 0 (by decide) (by decide)).trans x0C]
  exact src.lent ev

abbrev models : Models header.assumed := ((), (), ())

/-- Behind `strlen`: x0 is 4, memory and SP are as before the call. -/
theorem behind_strlen : ∃ h w, Here h (sizeAt 3) w ∧ header.AsDescribed models 0 machine own h ∧ w.g[0] = 4#64 ∧ w.sp = c.sp ∧ w.V = c.V := by
  obtain ⟨u, passed, here, snap⟩ := to_strlen
  have row := Library.Site.of (library := targets) (target := 0x10000890) (i := 2) (room := 4608) (F := 32) ls safe (by decide +kernel) ⟨_, mov⟩ (by decide)
    (show StackGiven (32 + 4608) machine start from stack) spC (by decide) (by decide) (by decide)
  obtain ⟨v, go, ev, _⟩ := enter (d := 0x10000890) row here snap
  have link : v.regs.gpr[30] = 0x1000086c#64 := ev.regs.link
  obtain ⟨xs, len, nz, lent⟩ := source ev
  obtain ⟨t, retv, last, endSnap, floats⟩ := stub ev.regs.cursor link
  have x0 : t.regs.gpr[0] = 4#64 := by rw [endSnap.2.1]; simp
  have same : ∀ q, Untagged q → memory t q = memory v q := endSnap.2.2.2.2
  have height := endSnap.2.2.1
  refine ⟨[⟨0, v, t, .none⟩], ⟨t.regs.gpr, c.sp, none, c.V⟩, ⟨t, ?_, last,
    ⟨ev.snap.1.trans endSnap.1, rfl, height.trans ev.regs.sp, trivial, fun q low => (same q low).trans (ev.snap.2.2.2.2 q low)⟩⟩, ?_, x0, rfl, rfl⟩
  · refine passed.back (f := strlen.far 0 own start) (how := .call) rfl (by decide) ?_ go retv
    rw [here.1]
    change sizeAt 2 ∈ [0 + BitVec.ofNat 64 0x10000868]
    decide +kernel
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨strlen, (), .here, rfl, ⟨⟨?_, endSnap.1, height, ?_, floats, fun q low _ _ => same q low, ⟨?_, nofun, trivial⟩⟩, nofun⟩⟩
    · rw [link]
      exact last
    · intro j hj lo _
      rw [endSnap.2.1]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    · intro ys ny a
      rw [Library.C.string_one ny nz a lent.area.none, len]
      exact x0

/-- `size` ends, jumps to `plus_one`, and that returns into `room_for`: five bytes are to be asked for. -/
theorem before_malloc : ∃ h y, Here h (at_ 3) y ∧ header.AsDescribed models 0 machine own h ∧ y.g[0] = 5#64 ∧ y.sp = low start + BitVec.ofNat 64 16 ∧ y.V = c.V := by
  obtain ⟨h, w, here, described, four, height, view⟩ := behind_strlen
  have sp1 : w.sp = low start + BitVec.ofNat 64 0 := height.trans loc1
  have acc := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp1
  have fp : Saved.Spill w.V (low start + BitVec.ofNat 64 0) 8 b.g[29] := by rw [view]; exact slots.1
  have back : Saved.Spill w.V (low start + BitVec.ofNat 64 8) 8 (at_ 3) := by rw [view]; exact slots.2
  have here1 := here.path (Size.Steps.size.path1.body (img := Size.image) ls safe det start _ w b.g[29] (at_ 3)
    (stack_scope (m := held) h acc.1) (FrameSlots.aligned grant 0 (by decide) sp1) (FrameSlots.readPair grant (by decide) sp1 fp back))
  let z : StateSnap := Size.Steps.size.path1.out Size.image w b.g[29] (at_ 3)
  have here2 : Here h (plusAt 0) { z with fl := none } := here1.step (ls.planAt 4 (by decide)) fun u at4 snap => by
    obtain ⟨v, moved, _, there, after⟩ := KnownCall.tail (scope := fun _ => False) ls lp (by decide) safe det (by decide +kernel) at4 snap
    exact ⟨v, moved, there, after⟩
  have here3 := here2.path (PlusOne.Steps.plus_one.path0.body (img := PlusOne.image) lp safe det start (fun _ => False) { z with fl := none })
  let y : StateSnap := PlusOne.Steps.plus_one.path0.out PlusOne.image { z with fl := none }
  have z0 : z.g[0] = 4#64 := by
    change ((w.g.setIfInBounds 29 _).setIfInBounds 30 _)[0] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact four
  have y0 : y.g[0] = 5#64 := by
    change (z.g.setIfInBounds 0 (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (plusAt 0) z.g z.sp 0#4)).1)[0] = _
    rw [Vector.getElem_setIfInBounds_self]
    refine (Transfer.addImm z.g (plusAt 0) z.sp 0#5 0#5 1#12 (by decide)).trans ?_
    rw [show z.g[(0#5 : BitVec 5).toNat] = 4#64 from z0]
    decide
  have link : y.g[30] = at_ 3 := by
    change (((w.g.setIfInBounds 29 _).setIfInBounds 30 (at_ 3)).setIfInBounds 0 _)[30] = _
    simp
  refine ⟨h, y, here3.step (lp.planAt 1 (by decide)) fun u at1 snap => ?_, described, y0, FrameSlots.move sp1 (by decide +kernel), view⟩
  obtain ⟨v, moved, there, after, _⟩ := Return.internal (scope := fun _ => False) safe det (Layout.checkedRet lp (i := 1) (by decide +kernel)) ⟨_, lr.code 3 (by decide)⟩ at1 snap link
  exact ⟨v, moved, there, after⟩

/-- At instruction 3 `room_for` asks for five bytes, and those at 0x1100 fit. -/
theorem reaches : ∃ h v, header.ComesTo models 0 machine start own 1 malloc () .call h v ∧
    header.AsDescribed models 0 machine own h ∧ arg 64 v 0 = 5#64 ∧ Fitting machine (own.bytes []) own.errno v 0x1100#64 5 := by
  obtain ⟨h, y, ⟨u, passed, here, snap⟩, described, five, height, view⟩ := before_malloc
  have row := Library.Site.of (library := targets) (target := 0x10000894) (i := 3) (room := 4624) (F := 16) lr safe (by decide +kernel) (called 0x10000894 (by decide +kernel))
    (by decide) (show StackGiven (16 + 4624) machine start from stack) (height.trans (upper start).symm) (by decide) (by decide) (by decide)
  obtain ⟨v, go, ev, owed⟩ := enter (d := 0x10000894) row here snap
  refine ⟨h, v, ⟨.there .here, by show 0x10000894#64 ≠ 0#64; decide, ⟨0x1000083c, by decide, u, passed, ?_, go, StaysFor.ofWalks ev.snap.1⟩, owed, ⟨trivial, trivial⟩⟩,
    described, (ev.regs.regs 0 (by decide) (by decide)).trans five, block_fits ev.snap.1 ?_⟩
  · exact here
  · intro i hi
    have low := Library.untagged_at available.read.low hi
    have eq : memory v (0x1100#64 + BitVec.ofNat 64 i) = y.V (0x1100#64 + BitVec.ofNat 64 i) := ev.snap.2.2.2.2 _ low
    rw [eq, view]
    apply Library.outside_frame (room := 4608) effC
    exact fun hit => away _ List.mem_cons_self _ hit (.inr ⟨i, by omega, rfl⟩)

theorem gives : header.ExampleGives 1 ((), (), ()) allowed (fun _ _ => 4640) (fun _ _ => []) .fixed := by
  obtain ⟨h, v, came, described, five, fit⟩ := reaches
  refine ⟨0, plan, machine, start, own, (), held, ready, malloc, (), .call, h, v, .reg 0, .c, 0x1100#64, came, described, rfl, ?_⟩
  change Fitting machine (own.bytes []) own.errno v 0x1100#64 (arg 64 v 0).toNat .c
  rw [five]
  exact fit
end CertiFFI.Card.Tests.RoomFor.Gives

namespace CertiFFI.Card.Tests.RoomFor
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint
/-- "abcd": the function comes to its call of `malloc` and asks for five bytes, and a new block of that size fits. -/
theorem Example.gives_malloc : ∃ _ : Unit, header.ExampleGives 1 ((), (), ()) allowed (fun _ _ => 4640) (fun _ _ => []) .fixed := ⟨(), Gives.gives⟩
end CertiFFI.Card.Tests.RoomFor
end
