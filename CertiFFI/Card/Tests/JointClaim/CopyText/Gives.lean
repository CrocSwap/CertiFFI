/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.CopyText.Example
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
/-! On "abcd", `copy_text` reaches `malloc` asking for five bytes. A block fits.
`both` gives one library model in which either answer can occur.
The two instructions for `strlen` stand in for this one text.
Neither theorem says that a real `malloc` gives a block here. -/
noncomputable section
namespace CertiFFI.Card.Tests.CopyText.Gives
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged TagEq)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open Example (start args held text address sp sites mapping writable checked
  baseEnv page home baseSafe tagEq_low areas_ apart onlyThese called)
open Steps.copy_text

def pool (q : BitVec 64) := Claim.bytes 0x1000#64 4 q ∨ Claim.bytes 0x1100#64 64 q

def own : Own := ⟨fun _ => pool, 0x1000, fun _ _ _ => False, pool, fun _ _ _ _ => False⟩

abbrev machine : Env := { baseEnv with writes := fun q => baseEnv.writes q ∨ own.whole q }

theorem safe : machine.Safe := by
  refine ⟨baseSafe.region, baseSafe.miss, baseSafe.low, ?_⟩
  intro p w hp j hj ⟨y, hy, htag⟩
  rcases hy with hy | hy
  · exact baseSafe.clear p w hp j hj ⟨y, hy, htag⟩
  · rcases hp with ⟨i, hi, rfl, _⟩
    have hi_bounds : 0x10000140 ≤ i ∧ i < 0x10000214 := by
      have ok : (sites.all fun k => decide (0x10000140 ≤ k ∧ k < 0x10000214)) = true := by decide +kernel
      have ok' : ∀ k ∈ sites, 0x10000140 ≤ k ∧ k < 0x10000214 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using ok
      exact ok' i hi
    have hpx : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat < 2^56 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hy with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega
    · have eq := tagEq_low hpx (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htag
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq; omega

theorem stack : StackGiven 4656 machine start := by
  have b0 := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x10000140#64 writable 7632 4656 (by decide) (by decide) (by decide +kernel) rfl
  refine ⟨⟨⟨b0.alignBot, b0.alignBits, b0.normal, b0.w16, b0.low, ?_⟩, b0.byte⟩, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  intro q hq
  obtain ⟨y, hy, htag⟩ := b0.inW q hq
  exact ⟨y, .inl hy, htag⟩

theorem away : AwayFrom own (header.allAreas 0 start () 4656 held) := by
  rw [areas_]
  intro a ma q ⟨j, hj, e⟩ h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
  rcases h with ⟨i, hi, e2⟩ | ⟨i, hi, e2⟩ <;>
    have eq := congrArg BitVec.toNat (e.symm.trans e2) <;>
    rcases ma with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega

theorem clear_code (pc : BitVec 64)
    (lo : 0x100001c0 ≤ pc.toNat) (hi : pc.toNat ≤ 0x10000210) :
    pc ≠ home ∧ ∀ c ∈ header.allAreas 0 start () 4656 held ++ [],
      ∀ i < 4, ¬ Claim.bytes c.start c.size (pc + BitVec.ofNat 64 i) := by
  rw [areas_]
  constructor
  · intro eq
    rw [eq] at lo
    exact absurd lo (by decide)
  · intro c mc i hi4 ⟨j, hj, e⟩
    have eq := congrArg BitVec.toNat e
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega

theorem ready : header.Ready allowed (fun _ _ => 4656) [] 0 accessPlan machine start own () held .fixed := by
  refine ⟨⟨rfl, by decide⟩, loaded Example.fn_code, safe, Platform.Linked.det checked,
    Example.entered, by decide, by decide +kernel, nofun, nofun, nofun, ?_, ?_, ?_, ?_,
    by rw [sp]; decide, fun _ => stack, ?_, fun _ => Iff.rfl, away,
    fun i hi => .inl ⟨i, hi, rfl⟩,
    ⟨⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩,
      nofun, List.nodup_nil, fun q hq => ⟨q, .inr hq, rfl⟩⟩,
    onlyThese, nofun, by unfold Header.Distinct; decide⟩
  · intro a ma _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl | rfl
    · exact ⟨called 0x100001c0 (by decide +kernel), nofun⟩
    · exact ⟨called 0x10000210 (by decide +kernel), nofun⟩
    · exact ⟨called 0x100001f0 (by decide +kernel), nofun⟩
  · intro a ma _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl | rfl
    · exact clear_code 0x100001c0#64 (by decide) (by decide)
    · exact clear_code 0x10000210#64 (by decide) (by decide)
    · exact clear_code 0x100001f0#64 (by decide) (by decide)
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial,
      ⟨⟨Example.given.count, Example.given.low, Example.given.aligned, Example.given.read,
        fun h => absurd rfl h⟩, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  · show arg 64 start 0 ≠ 0#64
    rw [address]; decide
  · show ApartAll [] (header.allAreas 0 start () 4656 held ++ [])
    rw [areas_]
    intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact .inr (.inl apart)

/-- Use the writable range up to SP to obtain store access for the first five bytes. -/
theorem available : Usable start 0x1100#64 5 := by
  have rd : ReadOK start (memory start) 0x1100#64 5 0 :=
    Platform.Linked.readElement (d := args) mapping 0x10000140#64 4352 5 0 rfl
      (by decide +kernel) (by decide +kernel)
  have b := Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites)
    (ret := home) 0x10000140#64 writable 4352 7936 (by decide) (by decide)
    (by decide +kernel) rfl
  refine ⟨⟨⟨rd.low, rd.normal⟩, ?_⟩, fun i hi => b.byte i (by omega)⟩
  intro i hi
  change (memory start (0x1100#64 + BitVec.ofNat 64 i)).isSome = true
  rw [rd.bytes i hi]
  rfl

theorem fits {v : State} (walk : Walks (seeReset start) (seeReset v))
    (same : ∀ i < 5, memory v (0x1100#64 + BitVec.ofNat 64 i) =
      memory start (0x1100#64 + BitVec.ofNat 64 i)) :
    Fitting machine (own.bytes []) own.errno v 0x1100#64 5 := by
  have incl : ∀ q, Claim.bytes 0x1100#64 5 q → own.bytes [] q := by
    rintro q ⟨i, hi, rfl⟩
    exact .inr ⟨i, by omega, rfl⟩
  refine ⟨by decide, by decide, ?_, incl, ?_, Walks.usable walk available ?_,
    fun q h => ready.heap.reach q (incl q h)⟩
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

open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms

/-- A one-step path has just one state to check before the end. -/
theorem single {E : Env} {s t : State} {avoid : State → Prop}
    (r : Run E 1 s t) (h : ¬ avoid s) : Library.Way avoid 1 s t := by
  intro main k
  obtain ⟨xs, ks, os, path, len, _⟩ := r.path main k
  refine ⟨xs, ks, os, path, len, ?_⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
  intro y hy
  cases List.mem_singleton.mp hy
  cases path with
  | cons pre _ _ => rw [pre]; exact h

theorem mov : machine.code 0x100001c0#64 0xd2800080#32 :=
  ⟨0x100001c0, by decide +kernel, rfl, by decide +kernel⟩
theorem ret : machine.code 0x100001c4#64 0xd65f03c0#32 :=
  ⟨0x100001c4, by decide +kernel, rfl, by decide +kernel⟩

theorem stub {v : State} (here : At machine 0x100001c0#64 v)
    (link : v.regs.gpr[30] = 0x10000158#64) :
    ∃ t, Returns .quiet machine v t .none own [] ∧ At machine 0x10000158#64 t ∧
      atState v (v.regs.gpr.setIfInBounds 0 4#64) v.regs.SP_EL0 none (memory v) t ∧
      Library.LowFloats v t := by
  have resume : machine.code 0x10000158#64 (listing.words 6) := Example.fn_code 6 (by decide)
  have step := stepMovzTimed safe ready.det (s₀ := v) (g := v.regs.gpr)
    (sp := v.regs.SP_EL0) (fl := none) (V := memory v) ⟨1, 0, 4, 0⟩ mov ret
    (continues_of_ok (by decide +kernel)) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨u, _, r1, mid, m⟩ := step v here ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩
  have val : IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1,0,4,0⟩ v.regs.gpr = 4#64 := by
    change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1,0,4,0⟩ (Vector.replicate 31 0) = 4#64
    decide +kernel
  rw [val] at m
  change atState v (v.regs.gpr.setIfInBounds 0 4#64) v.regs.SP_EL0 none (memory v) u at m
  have step' := stepRetTimed safe ready.det (s₀ := v) (g := v.regs.gpr.setIfInBounds 0 4#64)
    (sp := v.regs.SP_EL0) (fl := none) (V := memory v) ⟨30⟩ ret resume
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide) (by decide) (by simp [link])
  obtain ⟨t, _, r2, last, st⟩ := step' u mid m
  refine ⟨t, ⟨⟨⟨last.1.trans link.symm, st.2.2.1⟩, 2,
    Library.Way.append (single r1 ?_) (single r2 ?_)⟩, rfl⟩, last, st, low_run (r1.append r2)⟩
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

theorem laid : Steps.copy_text.Loaded image accessPlan machine := loaded Example.fn_code

abbrev saved := path0.out image (initial start)

theorem prologue :
    ∃ u, Passed (calls start own) machine start [] u ∧ At machine (site image 5) u ∧
      atSnap start saved u := by
  have st : StackGiven (48 + 4608) machine start := stack
  have grant := Library.StackGiven.frame st (by decide) (by decide)
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 start)
  have a2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (loc2 start)
  have a3 := FrameSlots.grantAt grant 32 8 8 (by decide) (by decide) (by decide) (loc3 start)
  obtain ⟨u, _, here, snap, log⟩ := path0.body (img := image) laid safe ready.det start
    (touch start held []) (initial start)
    (stack_scope [] a0.1) (FrameSlots.aligned grant 3 (by decide) (FrameSlots.top _ 48)) a0.2
    (stack_scope [] a2.1) (FrameSlots.aligned grant 0 (by decide) (loc0 start)) a2.2
    (stack_scope [] a3.1) a3.2 (FrameSlots.aligned grant 0 (by decide) (loc0 start))
    start ready.here (startSnap start)
  exact ⟨u, (noFar onlyThese).passed .start log, here, snap⟩

theorem enter {u : State} {pc target : BitVec 64} {w : StateSnap} {d : Nat}
    (row : Library.Site accessPlan machine targets start pc target 4608 w)
    (here : At machine pc u) (snap : atSnap start w u) :
    ∃ v, Library.Calls machine target u v ∧ PathCall.Entry machine target pc start w v ∧
      Owed machine start (.at_ d) .call target 4608 v := by
  obtain ⟨v, ent⟩ := Return.enter (t := w) (scope := fun _ => False) safe ready.det row.row
    ⟨(Run.refl machine u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry machine target pc start w v := .ofEntered (u := u) (scope := fun _ => False) (plan := accessPlan)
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

abbrev First (v : State) :=
  PathCall.Entry machine 0x100001c0#64 (site image 5) start saved v

theorem source {v : State} (ev : First v) :
    ∃ xs : List (BitVec 8), xs.length = 4 ∧ Library.C.NoZero xs ∧
      Library.C.Lent (own.bytes []) 4608 v v.regs.gpr[0] (xs ++ [0#8]) := by
  have clear : ∀ i < text.length, ¬ Library.Stack 4656 start (arg 64 start 0 + BitVec.ofNat 64 i) := by
    rw [address]
    intro i hi
    change i < 5 at hi
    change ¬ InFootX 7632#64 4656 _
    rintro ⟨j, hj, e⟩
    have eq := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    omega
  have far : ∀ i < text.length, ¬ own.whole (arg 64 start 0 + BitVec.ofNat 64 i) :=
    fun i hi => away _ (List.mem_cons_of_mem _ List.mem_cons_self) _ ⟨i, hi, rfl⟩
  obtain ⟨xs, cut, nz, lent⟩ := text_lent Example.given (by rw [address]; decide) clear far
  have len := congrArg List.length cut
  rw [List.length_append] at len
  change 5 = xs.length + 1 at len
  have src := source_after_heap (own := own) (h := []) (out := saved)
    (F := 48) (room := 4608) lent (.ofWalks (.refl _)) (stack_at start)
    (fun q _ _ _ => Library.outside_frame (room := 4608) (entry_memory start).2 q)
    (fun _ h => h)
  refine ⟨xs, by omega, nz, ?_⟩
  have ptr : v.regs.gpr[0] = srcPtr start :=
    (ev.regs.regs 0 (by decide) (by decide)).trans (entry_regs start).1
  rw [ptr]
  exact src.lent ev

abbrev models : Models header.assumed := ((), (), (), ())

theorem through_strlen :
    ∃ h t w, Passed (calls start own) machine start h t ∧
      header.AsDescribed models 0 machine own h ∧ At machine (site image 6) t ∧
      atSnap start w t ∧ w.g[0] = 4#64 ∧ w.sp = frameBase start ∧ w.V = saved.V := by
  obtain ⟨u, passed, here, snap⟩ := prologue
  have row := Library.Site.of (library := targets) (target := 0x100001c0#64) (i := 5)
    (room := 4608) (F := 48) laid safe (by decide +kernel) ⟨_, mov⟩ (by decide)
    stack (stack_at start) (by decide) (by decide) (by decide)
  obtain ⟨v, go, ev, _⟩ := enter (d := 0x100001c0) row here snap
  have link : v.regs.gpr[30] = 0x10000158#64 := ev.regs.link
  obtain ⟨xs, len, nz, lent⟩ := source ev
  obtain ⟨t, retv, last, endSnap, floats⟩ := stub ev.regs.cursor link
  have x0 : t.regs.gpr[0] = 4#64 := by rw [endSnap.2.1]; simp
  have same : ∀ q, Untagged q → memory t q = memory v q := endSnap.2.2.2.2
  have height := endSnap.2.2.1
  let w : StateSnap := ⟨t.regs.gpr, saved.sp, none, saved.V⟩
  refine ⟨[⟨0, v, t, .none⟩], t, w, ?_, ?_, last,
    ⟨ev.snap.1.trans endSnap.1, rfl, height.trans ev.regs.sp, trivial,
      fun q low => (same q low).trans (ev.snap.2.2.2.2 q low)⟩,
    x0, stack_at start, rfl⟩
  · refine passed.back (f := strlen.far 0 own start) (how := .call) rfl (by decide) ?_ go retv
    rw [here.1]
    change site image 5 ∈ [0 + BitVec.ofNat 64 0x10000154]
    decide +kernel
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    refine ⟨strlen, (), .here, rfl, ⟨⟨?_, endSnap.1, height, ?_, floats,
      fun q low _ _ => same q low, ⟨?_, nofun, trivial⟩⟩, nofun⟩⟩
    · rw [link]
      exact last
    · intro j hj lo _
      rw [endSnap.2.1]
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    · intro ys ny a
      rw [Library.C.string_one ny nz a lent.area.none, len]
      exact x0

/-- At instruction 8, the call asks for five bytes and those bytes fit at 0x1100. -/
theorem reaches :
    ∃ h v, header.ComesTo models 0 machine start own 1 malloc () .call h v ∧
      header.AsDescribed models 0 machine own h ∧ arg 64 v 0 = 5#64 ∧
      Fitting machine (own.bytes []) own.errno v 0x1100#64 5 := by
  obtain ⟨h, t, w, passed, described, at6, snap6, four, height, mem⟩ := through_strlen
  obtain ⟨u, _, at8, snap8, log⟩ := path1.body (img := image) laid safe ready.det
    start (touch start held h) w t at6 snap6
  have prev := (noFar onlyThese).passed passed log
  have sp8 : (path1.out image w).sp = frameBase start := height
  have row := Library.Site.of (library := targets) (target := 0x10000210#64) (i := 8)
    (room := 4608) (F := 48) laid safe (by decide +kernel) (called 0x10000210 (by decide +kernel))
    (by decide) stack sp8 (by decide) (by decide) (by decide)
  obtain ⟨v, go, ev, owed⟩ := enter (d := 0x10000210) row at8 snap8
  have five : arg 64 v 0 = 5#64 :=
    (ev.regs.regs 0 (by decide) (by decide)).trans (path1_regs w (k := 4) four).1
  refine ⟨h, v, ⟨.there .here, ?_, ⟨0x10000160, by decide,
    u, prev, at8, go, StaysFor.ofWalks ev.snap.1⟩, owed, ⟨trivial, trivial⟩⟩,
    described, five, fits ev.snap.1 ?_⟩
  · show 0x10000210#64 ≠ 0#64
    decide
  · intro i hi
    have low := Library.untagged_at available.read.low hi
    have eq : memory v (0x1100#64 + BitVec.ofNat 64 i) = w.V (0x1100#64 + BitVec.ofNat 64 i) :=
      ev.snap.2.2.2.2 _ low
    rw [eq, mem]
    apply Library.outside_frame (room := 4608) (entry_memory start).2
    have clear : Clear own start := fun q hit => away _ List.mem_cons_self q hit
    exact fun hit => clear _ hit (.inr ⟨i, by omega, rfl⟩)

theorem gives : header.ExampleGives 1 ((), (), (), ()) allowed (fun _ _ => 4656) (fun _ _ => []) .fixed := by
  obtain ⟨h, v, came, described, five, fit⟩ := reaches
  refine ⟨0, accessPlan, machine, start, own, (), held, ready,
    malloc, (), .call, h, v, .reg 0, .c, 0x1100#64, came, described, rfl, ?_⟩
  change Fitting machine (own.bytes []) own.errno v 0x1100#64 (arg 64 v 0).toNat .c
  rw [five]
  exact fit

/-- The same call and library memory admit both a null return and a new block. -/
theorem both :
    ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (lib : Own)
      (hid : Hidden header.guard) (m : header.Held),
      header.Ready allowed (fun _ _ => 4656) (header.handed []) base plan E s lib hid m .fixed ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet →
        a.Holds value header.caller base lib E s (header.code base :: header.reaches base)
          (header.fars base lib s) touch k) 0 header.assumed models) ∧
      ∃ a x how h v z al p, header.ComesTo models base E s lib 1 a x how h v ∧
        header.AsDescribed models base E lib h ∧ a.outside = .system (.gives z al) ∧
        (∃ t r, Returns a.outside E v t r lib h ∧ arg 64 t 0 = 0#64) ∧
        ∃ t r n, Returns a.outside E v t r lib h ∧ arg 64 t 0 = p ∧
          lib.New (⟨1, v, t, r⟩ :: h) (lib.bytes h) (lib.given h) t p (z.of v) n al := by
  have sound := result.sound
  simp only [Header.sound, Bool.and_eq_true, and_assoc] at sound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, assumed, _⟩ := sound
  obtain ⟨⟨fs, _⟩, ⟨fm, _⟩, ⟨fc, _⟩, rest⟩ := result.fair ()
  exact both_answers header 1 models allowed (fun _ _ => 4656) (fun _ _ => [])
    (List.all_eq_true.mp assumed) ⟨fs, fm, fc, rest⟩ gives

end CertiFFI.Card.Tests.CopyText.Gives
end
