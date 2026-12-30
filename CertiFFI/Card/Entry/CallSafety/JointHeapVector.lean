/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointSystemVector
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
/-! The rules of JointHeapRules.lean and LibraryHeap.lean for a function that works with vector registers (`Vectors.used`) and calls functions that hand out blocks of memory or take them back.
`VecHeap … s origin h pc x` is `HeapRest` for a state that also names the 32 vector registers (`x.v`): `s` is our entry, `origin` the state behind the last call, `h` the calls so far. The steps:
  `VecHeap.step`           a step or a way with vector instructions, a `vectorK.step` of the tool
  `VecHeap.scalar`         own instructions without vector registers, a `pathK.body` of the tool
  `VecHeap.known`          a certified run whose end depends on the way
  `VecHeap.into`           over a BL into a function of ours, at any depth, and `VecHeap.back` its return
  `VecHeap.callStays`      over a BL to an assumed function, for EVERY return that may come
  `VecHeap.blrStays`       the same for a call through a pointer (BLR)
  `VecHeap.allocator`, `VecHeap.allocatorMove`, `VecHeap.takes`   the program's own allocator behind three pointers, in the words of LibraryHeap.lean
  `VecHeap.finish`         the return
and `VecHeap.ends` at the beginning. `apart` (`NoFar`): our own instructions don't stand where an assumed function begins.
Between two calls the lower halves of v8 to v15 may change; only `finish` asks that they are as at our entry. Of the vector registers an assumed function keeps only these lower halves: `Simd.Frame` behind each call.
NOT FOR: functions that sign their return address; functions with exits, or that end with a jump into an assumed function; `Vectors.float`, for FPCR is not named here. -/
open IsaWitness.Release.Export.KitMem (Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Std.Simd (bank)
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {own : Own}
  {lands : List (BitVec 64)} {Done : History → State → Prop} {s origin : State} {h : History} {pc next target : BitVec 64} {x y : Simd.Snap} {n room : Nat}

/-- What holds on the way, whatever the registers are. Unlike `BeforeHeap` it does not say that the lower halves of v8 to v15 are as at the entry; unlike `BeforeVec` it allows an allocator. -/
structure BeforeVecHeap (fars : List Far) (own : Own) (E : Env) (s origin : State) (h : History) (u : State) : Prop where
  passed : Passed fars E s h u
  stays : StaysFor own.leaves s origin

/-- Whoever stands at `pc` after the calls `h`, with the registers, vector registers and memory of `x`, comes to a good end. -/
def VecHeap (plan : AccessPlan) (E : Env) (scope : History → BitVec 64 → Prop) (fars : List Far) (own : Own) (Done : History → State → Prop)
    (s origin : State) (h : History) (pc : BitVec 64) (x : Simd.Snap) (lands : List (BitVec 64) := []) : Prop :=
  ∀ u, BeforeVecHeap fars own E s origin h u → At E pc u → Simd.atSnap origin x u → Sure true plan (fun _ => E) scope fars lands s.regs.SP_EL0 Done h u

/-- Own instructions, vector instructions among them, never stand where an assumed function begins. -/
theorem NoFar.log {u t : State} (apart : NoFar plan fars) (p : Passed fars E s h u) {P : BitVec 64 → Prop} (r : SimdRecord.Log plan E P n u t) : Passed fars E s h t := by
  refine p.on (n := n) ?_
  intro main k
  obtain ⟨xs, ks, os, path, len, each⟩ := r.visits main k
  refine ⟨xs, ks, os, path, len, ?_⟩
  intro st mem forbidden
  obtain ⟨ok, _, op, al, row, _⟩ := each st mem
  rcases forbidden with home | ⟨_, f, mf, e⟩
  · exact ok.1 home.1
  · exact apart f mf (op, al) (e ▸ row)

/-- The beginning: what `WorksJoint` asks of such a function, after its premises are there. -/
theorem VecHeap.ends {far : Far} {more : List Far} {Good : (full : Bool) → History → State → Prop} {out : StateSnap} (own : Own) (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
      VecHeap plan E scope (far :: more) own (fun h t => Simd.Enabled t ∧ Good true h t) s s [] pc ⟨out, bank s⟩ lands) :
    Ends true (far :: more) false lands none plan (fun _ => E) s scope Good := by
  cases lands <;> exact fun enabled low link => (rest low link s ⟨.start, .ofWalks (.refl _)⟩ here ⟨snap, rfl, enabled rfl⟩).mono fun _ _ d => ⟨fun _ => d.1, d.2⟩

/-- What was ours all the time since the entry can still be used. -/
theorem VecHeap.stays (rest : StaysFor own.leaves s origin → VecHeap plan E scope fars own Done s origin h pc x lands) : VecHeap plan E scope fars own Done s origin h pc x lands :=
  fun u prev => rest prev.stays u prev

/-- The stack that our caller lends can still be used behind a call. -/
theorem VecHeap.grant {p : BitVec 64} (grant : ByteBudget E s p n) (clear : ∀ q, IsaWitness.Release.Export.KitMem.InFootX p n q → ¬ own.whole q)
    (rest : ByteBudget E origin p n → VecHeap plan E scope fars own Done s origin h pc x lands) : VecHeap plan E scope fars own Done s origin h pc x lands :=
  fun u prev => rest (prev.stays.budget grant fun q b => .inl (clear q b)) u prev

/-- A step or a way with vector instructions. -/
theorem VecHeap.step (apart : NoFar plan fars) (path : SimdRecord.Contract plan E (scope h) n pc next (Simd.atSnap origin x) (Simd.atSnap origin y))
    (rest : VecHeap plan E scope fars own Done s origin h next y lands) : VecHeap plan E scope fars own Done s origin h pc x lands := by
  intro u prev here snap
  obtain ⟨v, log, there, snap'⟩ := path u here snap
  exact .own (n := n) (t := v) log (rest v ⟨apart.log prev.passed log, prev.stays⟩ there snap')

/-- Own instructions without vector registers. `ok` is `keeps` of the generated file, `path` a `pathK.body` with its conditions filled in, for every plan with this listing. -/
theorem VecHeap.scalar {base : BitVec 64} {text : Listing.Text} {width : Nat → Nat} {a z : StateSnap} {v : IsaWitness.Std.Simd.Bank} (apart : NoFar plan fars) (l : Layout.Placed plan E base text width)
    (ok : ((List.range text.count).all fun i => SimdRecord.keepsVectors (text.op i)) = true)
    (path : ∀ plan, Layout.Placed plan E base text width → RecordedContractN plan E (scope h) n pc next (atSnap origin a) (atSnap origin z))
    (rest : VecHeap plan E scope fars own Done s origin h next ⟨z, v⟩ lands) : VecHeap plan E scope fars own Done s origin h pc ⟨a, v⟩ lands :=
  .step apart (SimdRecord.Contract.lift l ok path v) rest

/-- A certified run whose end depends on the way. `fs`: our function, the called one, and all that it reaches. -/
theorem VecHeap.known {fs : List Code} (apart : NoFar plan fars) (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true)
    (step : ∀ u, At E pc u → atSnap origin x.core u → ∃ n v next after, Run E n u v ∧ Recorded (onlyIn fs plan) E (scope h) n u v ∧ At E next v ∧ atSnap origin after v ∧
      VecHeap plan E scope fars own Done s origin h next ⟨after, x.v⟩ lands) :
    VecHeap plan E scope fars own Done s origin h pc x lands := by
  intro u prev here snap
  obtain ⟨n, v, next, after, moved, log, there, snap', rest⟩ := step u here snap.1
  exact .own (n := n) (t := v) (SimdRecord.Log.ofScalar moved (recorded_wider log)) (rest v ⟨apart.passed prev.passed (recorded_wider log), prev.stays⟩ there
    ⟨snap', (show bank v = bank u from funext moved.vec).trans snap.2.1, SimdRecord.enabledRecorded log (kept_onlyIn loaded kept) snap.2.2⟩)

/-- Over a BL into a function of ours: its instructions follow, up to `VecHeap.back`. -/
theorem VecHeap.into {fs : List Code} (apart : NoFar plan fars) (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true) (good : E.Safe) (det : CodeDet E.code) (row : Return.CallRow (onlyIn fs plan) E pc target)
    (rest : VecHeap plan E scope fars own Done s origin h target ⟨Return.link pc x.core, x.v⟩ lands) : VecHeap plan E scope fars own Done s origin h pc x lands :=
  .known apart loaded kept fun u here snap => by
    obtain ⟨v, ent⟩ := Return.enter (scope := scope h) good det row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
    exact ⟨1, v, target, _, ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, rest⟩

/-- The return of such a function, behind the BL. -/
theorem VecHeap.back {fs : List Code} (apart : NoFar plan fars) (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true) (good : E.Safe) (det : CodeDet E.code) (row : Return.RetRow (onlyIn fs plan) E pc) (there : ∃ w, E.code target w)
    (lr : x.core.g[30] = target) (rest : VecHeap plan E scope fars own Done s origin h target x lands) : VecHeap plan E scope fars own Done s origin h pc x lands :=
  .known apart loaded kept fun _ here snap => by
    obtain ⟨v, moved, stop, after, log⟩ := Return.internal (scope := scope h) good det row there here snap lr
    exact ⟨1, v, target, _, moved, log, stop, after, rest⟩

/-- Our return. `lr`: x30 holds again what it held at the entry. `frame`: so do the lower halves of v8 to v15. -/
theorem VecHeap.finish {base : BitVec 64} {text : Listing.Text} {width : Nat → Nat} {i : Nat} (loaded : Layout.Placed plan E base text width) (good : E.Safe) (det : CodeDet E.code) (ok : Layout.retOK text i = true)
    (low : E.ret.toNat < 2^55) (lr : x.core.g[30] = E.ret) (frame : Simd.Frame (bank s) x.v)
    (post : ∀ t, t.regs._PC = E.ret → LowFloats s t → StaysFor own.leaves s origin → Simd.atSnap origin x t → Done h t) : VecHeap plan E scope fars own Done s origin h (Layout.pc base text i) x lands := by
  intro u prev here snap
  have row := Layout.checkedRet loaded ok
  obtain ⟨_, placed⟩ := row.placed
  obtain ⟨t, ret, stop, result, trace⟩ := Recorded.stepReturn (P := scope h) (v := x.core) good det row.code (by rwa [lr]) lr here snap.1 placed
  have all : Simd.atSnap origin x t := SimdRecord.scalarSnap (OSWitness.Standard.v1QuietK 0 0) det row.code (Or.inl ⟨SimdRecord.retNoRaise, SimdRecord.retKeepsControls⟩) here ret snap result
  exact .own (t := t) (SimdRecord.Log.ofScalar ret trace) (.done (post t stop (low_of_frame (all.2.1 ▸ frame)) prev.stays all))

/-! ## Calls -/
variable {k : Nat} {f : Far} {c : Library.Contract}

/-- The common part of `callStays` and `blrStays`: from the first state `v` in the called function on. -/
theorem VecHeap.over {u v : State} (prev : BeforeVecHeap fars own E s origin h u) (hit : fars[k]? = some f) (same : f.own = own) (place : u.regs._PC ∈ f.places .call)
    (go : Goes E f.entry false f.target u v) (log : f.entry.pointer = false → Recorded plan E (scope h) 1 u v) (there : There E f.entry false f.target v)
    (walk : Walks (seeReset origin) (seeReset v)) (link : v.regs.gpr[30] = pc + 4#64) (height : v.regs.SP_EL0 = x.core.sp)
    (reg : ∀ j (hj : j < 31), j ≠ 30 → v.regs.gpr[j] = x.core.g[j]) (mem : ∀ q, Untagged q → memory v q = x.core.V q)
    (vec : bank v = x.v) (on : Simd.Enabled v)
    (resume : ∃ w, E.code (pc + 4#64) w) (stack : ByteBudget E s (x.core.sp - BitVec.ofNat 64 room) room) (below : x.core.sp.toNat < s.regs.SP_EL0.toNat) (level : x.core.sp.toNat % 16 = 0)
    (clear : ∀ q, Library.Lent room x.core q → ¬ own.whole q) (d : own.Tidy h) (within : own.Within h) (block : own.OwesBlock h v f.outside)
    (assume : StaysFor own.leaves s v → Owed E s f.entry .call f.target room v → Answers f.mayEnd f.outside false .call c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (still : ∀ t, c.Gives v t → Simd.Enabled v → Simd.Enabled t)
    (rest : ∀ t record w, Returns f.outside E v t record own h → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room x.core (c.Changes v) w → StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t → Simd.Frame x.v (bank t) →
      VecHeap plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) ⟨w, bank t⟩ lands) :
    Sure true plan (fun _ => E) scope fars lands s.regs.SP_EL0 Done h u := by
  have stays : StaysFor own.leaves s v := prev.stays.trans (.ofWalks walk)
  obtain ⟨behaves, update⟩ := assume stays
    ⟨there, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact resume, by rw [height]; exact stays.budget stack fun q b => .inl (clear q b), by rw [height]; exact level⟩
  refine Sure.into (how := .call) hit (by decide) place go log (height ▸ below) (by rw [same]; exact behaves.some) ?_
  intro t record ret
  have passed := prev.passed.back (how := .call) hit (by decide) place go ret
  rw [same] at ret
  obtain ⟨ready, back⟩ := kept_system (behaves.each t record ret)
  have continue_ : StaysFor own.leaves s t := stays.trans (back.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun b => no (within _ b), fun b => no (block.taken_whole d b)⟩
    · exact .inr err))
  let w : StateSnap := ⟨t.regs.gpr, x.core.sp, none, memory t⟩
  refine rest t record w ret back.gives (update t record ret) rfl rfl ⟨rfl, ?_, ?_⟩ ((StaysFor.ofWalks walk).trans back.stays) (vec ▸ frame_of_low back.float) t
    ⟨passed, continue_⟩ (link ▸ ready) ⟨⟨.refl _, rfl, back.sp.trans height, trivial, fun _ _ => rfl⟩, rfl, still t back.gives on⟩
  · exact fun j hj ge ne => (back.saved j hj ge ne).trans (reg j hj ne)
  · intro q low has no far
    have atV : memory v q = x.core.V q := mem q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far

/-- Over a BL to an assumed function, for EVERY return that may come. `fs`: the function that contains the BL is among them. -/
theorem VecHeap.callStays {fs : List Code} {targets : List (BitVec 64)} {distance : Nat} (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true) (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site (onlyIn fs plan) E targets s pc target room x.core) (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target) (same : f.own = own) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room x.core q → ¬ own.whole q) (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Answers f.mayEnd f.outside false .call c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, PathCall.Entry E target pc origin x.core v → c.Owes room E v ∧ own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (still : ∀ v t, c.Gives v t → Simd.Enabled v → Simd.Enabled t)
    (rest : ∀ v t record w, PathCall.Entry E target pc origin x.core v → Returns f.outside E v t record own h → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room x.core (c.Changes v) w → StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t → Simd.Frame x.v (bank t) →
      VecHeap plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) ⟨w, bank t⟩ lands) :
    VecHeap plan E scope fars own Done s origin h pc x lands := by
  intro u prev here snap
  obtain ⟨v, ent⟩ := Return.enter (scope := scope h) good det site.row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.1.2⟩⟩
  have ev : PathCall.Entry E target pc origin x.core v := .ofEntered (u := u) ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have calls : Library.Calls E target u v := ⟨ent.run, ent.cursor, by rw [link, here.1]⟩
  have vec : bank v = x.v := (show bank v = bank u from funext ent.run.vec).trans snap.2.1
  obtain ⟨due, block, changes⟩ := owes v ev
  refine VecHeap.over prev hit same (by rw [here.1]; exact place) (by rw [entry, aim]; exact calls) (fun _ => recorded_wider ent.log) (by rw [entry, aim]; exact ent.cursor)
    ev.snap.1 link ent.snap.2.2.1 (fun j hj ne => ?_) ent.snap.2.2.2.2 vec (SimdRecord.enabledRecorded ent.log (kept_onlyIn loaded kept) snap.2.2) site.resume site.stack site.below site.level clear d within block
    (fun stays owed => ?_) (still v) (fun t record w => rest v t record w ev)
  · simp only [ent.snap.2.1]
    exact Return.link_arg pc _ ⟨j, hj⟩ ne
  · rw [entry, aim] at owed
    exact assume v ⟨u, prev.passed, here, calls, stays⟩ owed due changes

/-- The same through a pointer: BLR. `there`: code stands at the target. -/
theorem VecHeap.blrStays {ptr : Place} {rn : BitVec 5} {targets : List (BitVec 64)} (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room x.core) (there : ∃ w, E.code target w) (ok : SimdRecord.keepsVectors (.blr ⟨rn⟩) = true)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target) (same : f.own = own) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room x.core q → ¬ own.whole q) (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v → Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Answers f.mayEnd f.outside false .call c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, Through.Came E target pc origin x.core v → c.Owes room E v ∧ own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (still : ∀ v t, c.Gives v t → Simd.Enabled v → Simd.Enabled t)
    (rest : ∀ v t record w, Through.Came E target pc origin x.core v → Returns f.outside E v t record own h → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room x.core (c.Changes v) w → StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t → Simd.Frame x.v (bank t) →
      VecHeap plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) ⟨w, bank t⟩ lands) :
    VecHeap plan E scope fars own Done s origin h pc x lands := by
  intro u prev here snap
  obtain ⟨v, calls, walk, regs, height, mem⟩ := Through.stepBlr good det site.code there site.hrn site.reg here snap.1
  have ev : Through.Came E target pc origin x.core v := ⟨calls.there, walk, regs, height, mem⟩
  have vec : bank v = x.v := (show bank v = bank u from funext calls.step.vec).trans snap.2.1
  obtain ⟨due, block, changes⟩ := owes v ev
  refine VecHeap.over prev hit same (by rw [here.1]; exact place) (by rw [entry, aim]; exact calls) (fun no => by rw [entry] at no; cases no) (by rw [entry, aim]; exact calls.there)
    walk ev.link height ev.reg mem vec (branch_enabled (op := .blr ⟨rn⟩) det site.code ok here calls.step snap.2.2) site.resume site.stack site.below site.level clear d within block
    (fun stays owed => ?_) (still v) (fun t record w => rest v t record w ev)
  rw [entry, aim] at owed
  exact assume v ⟨u, prev.passed, here, calls, stays⟩ owed due changes

/-! ## The program's own allocator, in the words of LibraryHeap.lean -/
private theorem AfterHeap.weaker {room : Nat} {out w : StateSnap} {changes₁ changes₂ : BitVec 64 → Prop}
    (a : AfterHeap room out changes₁ w) (sub : ∀ q, changes₁ q → changes₂ q) : AfterHeap room out changes₂ w :=
  ⟨a.sp, a.saved, fun q low has no far => a.same q low has (fun c => no (sub q c)) far⟩

theorem VecHeap.allocator {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {z : Size} {al : Align} {zeros : Bool} {sz : Nat}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room x.core)
    (there : ∃ i, E.code target i) (ok : SimdRecord.keepsVectors (.blr ⟨rn⟩) = true)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.gives z al)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room x.core q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h (.allocator (.gives z al) zeros)) own h (.system (.gives z al)) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v →
      Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Answers f.mayEnd f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (size : ∀ v, Through.Came E target pc origin x.core v → z.of v = sz ∧ z.fits v) (nz : sz ≠ 0)
    (still : ∀ v t, c.Gives v t → Simd.Enabled v → Simd.Enabled t)
    (onNull : ∀ v t w, Through.Came E target pc origin x.core v → w.g[0] = 0#64 → arg 64 t 0 = 0#64 →
      own.Same h (⟨k, v, t, .none⟩ :: h) →
      w.V = memory t →
      AfterHeap room x.core (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      Simd.Frame x.v (bank t) → VecHeap plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) ⟨w, bank t⟩ lands)
    (onNew : ∀ v t w m, Through.Came E target pc origin x.core v → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, .none⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) sz m al →
      (zeros = true → ∀ i < sz, w.V (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8) →
      w.V = memory t →
      AfterHeap room x.core (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      Simd.Frame x.v (bank t) → VecHeap plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) ⟨w, bank t⟩ lands) :
    VecHeap plan E scope fars own Done s origin h pc x lands := by
  refine VecHeap.blrStays good det site there ok hit entry aim same place clear d within assume ?_ still ?_
  · intro v ent
    refine ⟨(is v).owes room E ⟨fun e => nz ((size v ent).1.symm.trans e), (size v ent).2⟩ trivial, by rw [kind]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent ret gives go regs mem after stays frame
    rw [kind] at ret go stays
    obtain rfl : record = Dealt.none := ret.2.2
    have after' : AfterHeap room x.core (own.bytes h) w :=
      after.weaker fun q ch => ((is v).changes q ch).elim id False.elim
    have stays' : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun no => ⟨no, id⟩
    rcases go with ⟨zero, sameH⟩ | ⟨m, fresh⟩
    · exact onNull v t w ent (by rw [regs]; exact zero) zero sameH mem after' stays' frame
    · have av := (size v ent).1
      rw [av] at fresh
      exact onNew v t w m ent (by rw [regs]; rfl) fresh (fun yes => by
        have zero := ((is v).gives t gives yes).resolve_left fresh.some
        rw [mem, ← av]
        exact zero) mem after' stays' frame

theorem VecHeap.allocatorMove {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {p : BitVec 64} {r sz : Nat} {z : Size} {al : Align}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room x.core)
    (there : ∃ i, E.code target i) (ok : SimdRecord.keepsVectors (.blr ⟨rn⟩) = true)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.moves r z al)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room x.core q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h (.allocator (.moves r z al) false)) own h (.system (.moves r z al)) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v →
      Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Answers f.mayEnd f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (pointer : ∀ v, Through.Came E target pc origin x.core v → arg 64 v r = p)
    (size : ∀ v, Through.Came E target pc origin x.core v → z.of v = sz ∧ z.fits v)
    (nz : sz ≠ 0) (due : p = 0#64 ∨ own.Ours h p)
    (still : ∀ v t, c.Gives v t → Simd.Enabled v → Simd.Enabled t)
    (onNull : ∀ v t w, Through.Came E target pc origin x.core v → arg 64 v r = p → z.of v = sz →
      w.g[0] = 0#64 → arg 64 t 0 = 0#64 → own.Same h (⟨k, v, t, .none⟩ :: h) →
      StaysFor (own.Block h p) v t →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      (∀ q, own.Block h p q → (memory v q).isSome = true → memory t q = memory v q) →
      w.V = memory t →
      AfterHeap room x.core (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      Simd.Frame x.v (bank t) → VecHeap plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) ⟨w, bank t⟩ lands)
    (onNew : ∀ v t w m, Through.Came E target pc origin x.core v → arg 64 v r = p → z.of v = sz → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, .none⟩ :: h) (fun q => own.bytes h q ∨ own.Block h p q)
        (fun r j => own.given h r j ∧ r ≠ p) t (arg 64 t 0) sz m al →
      (∀ j, own.given h p j → ∀ i < min j sz, (memory v (p + BitVec.ofNat 64 i)).isSome = true →
        w.V (arg 64 t 0 + BitVec.ofNat 64 i) = memory v (p + BitVec.ofNat 64 i)) →
      w.V = memory t →
      AfterHeap room x.core (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      Simd.Frame x.v (bank t) → VecHeap plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) ⟨w, bank t⟩ lands) :
    VecHeap plan E scope fars own Done s origin h pc x lands := by
  refine VecHeap.blrStays good det site there ok hit entry aim same place clear d within assume ?_ still ?_
  · intro v ent
    have av0 : arg 64 v r = p := pointer v ent
    have av1 : z.of v = sz := (size v ent).1
    have owesB : own.OwesBlock h v (.system (.moves r z al)) := by
      refine ⟨?_, ?_⟩
      · show z.of v ≠ 0; rwa [av1]
      · rwa [av0]
    refine ⟨(is v).owes room E ⟨owesB.1, (size v ent).2⟩ owesB, by rw [kind]; exact owesB, ?_⟩
    intro q ch
    rw [kind]
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact .inr (.inl taken)
  · intro v t record w ent ret _ go regs mem after stays frame
    have av0 : arg 64 v r = p := pointer v ent
    have av1 : z.of v = sz := (size v ent).1
    rw [kind] at ret go stays
    obtain rfl : record = Dealt.none := ret.2.2
    have takenIff : ∀ q, own.Taken h v (.system (.moves r z al)) q ↔ p ≠ 0#64 ∧ own.Block h p q := by
      intro q; change arg 64 v r ≠ 0#64 ∧ own.Block h (arg 64 v r) q ↔ _; rw [av0]
    have after' : AfterHeap room x.core (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w :=
      after.weaker fun q ch => by
        rcases (is v).changes q ch with lib | taken
        · exact .inl lib
        · exact .inr ((takenIff q).mp taken)
    have stays' : StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun ⟨h1, h2⟩ => ⟨h1, fun ht => h2 ((takenIff q).mp ht)⟩
    rcases go with ⟨zero, sameH, stayOld, copyOld⟩ | ⟨⟨m, fresh⟩, copied⟩
    · have whole_ := (StaysFor.ofWalks ent.walk).trans stayOld
      have stayOld := d.block_stays stayOld (p := p)
      rw [av0] at copyOld
      exact onNull v t w ent av0 av1 (by rw [regs]; exact zero) zero sameH stayOld whole_ copyOld mem after' stays' frame
    · rw [av0, av1] at fresh copied
      exact onNew v t w m ent av0 av1 (by rw [regs]; rfl) fresh (fun j g i hi there => by rw [mem]; exact copied j g i hi there) mem after' stays' frame

theorem VecHeap.takes {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {p : BitVec 64} {r : Nat}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room x.core)
    (there : ∃ i, E.code target i) (ok : SimdRecord.keepsVectors (.blr ⟨rn⟩) = true)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.takes r)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room x.core q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (dueCall : ∀ v, Through.Came E target pc origin x.core v → c.Owes room E v)
    (changes : ∀ v q, c.Changes v q → own.bytes h q ∨ own.Taken h v (.system (.takes r)) q)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v →
      Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Answers f.mayEnd f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (pointer : ∀ v, Through.Came E target pc origin x.core v → arg 64 v r = p) (due : p = 0#64 ∨ own.Ours h p)
    (still : ∀ v t, c.Gives v t → Simd.Enabled v → Simd.Enabled t)
    (rest : ∀ v t w, Through.Came E target pc origin x.core v → w.V = memory t →
      own.GoesOn h ⟨k, v, t, .none⟩ (.system (.takes r)) →
      AfterHeap room x.core (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      Simd.Frame x.v (bank t) → VecHeap plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) ⟨w, bank t⟩ lands) :
    VecHeap plan E scope fars own Done s origin h pc x lands := by
  refine VecHeap.blrStays good det site there ok hit entry aim same place clear d within assume ?_ still ?_
  · intro v ent
    have av0 : arg 64 v r = p := pointer v ent
    have owesB : own.OwesBlock h v (.system (.takes r)) := by
      show arg 64 v r = 0 ∨ own.Ours h (arg 64 v r)
      rwa [av0]
    refine ⟨dueCall v ent, by rw [kind]; exact owesB, ?_⟩
    intro q ch
    rw [kind]
    rcases changes v q ch with lib | taken
    · exact .inl lib
    · exact .inr (.inl taken)
  · intro v t record w ent ret _ go _ mem after stays frame
    have av0 : arg 64 v r = p := pointer v ent
    rw [kind] at ret go stays
    obtain rfl : record = Dealt.none := ret.2.2
    have takenIff : ∀ q, own.Taken h v (.system (.takes r)) q ↔ p ≠ 0#64 ∧ own.Block h p q := by
      intro q; change arg 64 v r ≠ 0#64 ∧ own.Block h (arg 64 v r) q ↔ _; rw [av0]
    have after' : AfterHeap room x.core (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w :=
      after.weaker fun q ch => by
        rcases changes v q ch with lib | taken
        · exact .inl lib
        · exact .inr ((takenIff q).mp taken)
    have stays' : StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun ⟨h1, h2⟩ => ⟨h1, fun ht => h2 ((takenIff q).mp ht)⟩
    exact rest v t w ent mem go after' stays' frame

/-- The assumption of the claim about this function, as `assume` in the rules above wants it, for each place `d` where it is called. -/
theorem Assumption.Holds.assumeHeap {a : Assumption} {value : a.says.Model} {us : Caller} {base : BitVec 64} {fs : List Code} {touch : History → BitVec 64 → Prop} {k d : Nat}
    (holds : a.Holds value us base own E s fs fars touch k) (some : a.entry.start base s ≠ 0#64) (listed : d ∈ a.calls) (at_ : pc = base + BitVec.ofNat 64 d) (plain : us.signs = false) (sys : us.outside = .system .none) :
    ∀ v, Comes (.system .none) fars own E s a.entry .call pc (a.entry.start base s) h v → Owed E s a.entry .call (a.entry.start base s) a.room v → (a.contract value us base own h).Owes a.room E v →
      (∀ q, (a.contract value us base own h).Changes v q → own.bytes h q ∨ own.Taken h v a.outside q ∨ touch h q) →
      Answers a.says.mayEnd a.outside false .call (a.contract value us base own h) E a.room v own h ∧ ∀ t record, Returns a.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ a.outside := by
  subst at_
  intro v comes owed due changes
  obtain ⟨behaves, more⟩ := (holds some).2.2 .call d listed h v (sys ▸ comes) owed due (fun _ => changes)
  exact ⟨plain ▸ behaves, fun t record ret => (more t record ret).1⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
