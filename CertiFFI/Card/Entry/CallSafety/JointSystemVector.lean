/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointSystemOwn
import CertiFFI.Card.Entry.CallSafety.JointVectorJump
/-! The rules of JointSystemRules.lean and JointSystemOwn.lean for a function that works with vector registers (`Vectors.used`) and calls assumed functions of which at least one may make system calls; the others may be `quiet`.
`HeapVec … s origin h pc x` is `HeapRest` for a state that also names the 32 vector registers (`x.v`): `s` is our entry, `origin` the state behind the last call, `h` the calls so far. The steps:
  `HeapVec.step`    a step or a way with vector instructions, a `vectorK.step` of the tool
  `HeapVec.scalar`  own instructions without vector registers, a `pathK.body` of the tool
  `HeapVec.known`   a certified run whose end depends on the way, above all a call of a PROVED function without vector registers
  `HeapVec.call`    over a BL to an assumed function, for EVERY return that may come
  `HeapVec.blr`     the same for a call through a pointer or a variable (BLR)
  `HeapVec.into`    over a BL into a function of ours, at any depth, and `HeapVec.back` its return
  `HeapVec.finish`  the return
and `HeapVec.ends` at the beginning. Between two calls the lower halves of v8 to v15 may change; only `finish` asks that they are as at our entry.
Of the vector registers an assumed function keeps only these lower halves. That vector instructions are still switched on behind a call is part of what the claim assumes of it (`Assumption.contract`; `Assumption.stillOn`). `Assumption.Holds.assume` turns that assumption into what `call` and `blr` ask.
Memory behind a call: `readOK_after_system`, `readOK_filled`, `writeOK_after_system`, with `HeapVec.stays`.
NOT FOR: headers in which NO assumed function may make system calls (there the claim's assumption wants `Comes .quiet`, and `Assumption.Holds.assume` doesn't fit); headers with an allocator (`noHeap`); functions that sign their return address; functions with exits, or that end with a jump into an assumed function; `Vectors.float`, for FPCR is not named here. -/
open IsaWitness.Release.Export.KitMem (Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {own : Own}
  {lands : List (BitVec 64)} {Done : History → State → Prop} {s origin : State} {h : History} {pc next target : BitVec 64} {x y : Simd.Snap}

/-- What holds on the way, whatever the registers are. Unlike `BeforeHeap` it does not say that the lower halves of v8 to v15 are as at the entry. -/
structure BeforeVec (fars : List Far) (own : Own) (E : Env) (s origin : State) (h : History) (u : State) : Prop where
  noHeap : fars.any (·.outside.allocates) = false
  passed : Passed fars E s h u
  stays : StaysFor own.leaves s origin

/-- Whoever stands at `pc` after the calls `h`, with the registers, vector registers and memory of `x`, comes to a good end. -/
def HeapVec (plan : AccessPlan) (E : Env) (scope : History → BitVec 64 → Prop) (fars : List Far) (own : Own) (Done : History → State → Prop)
    (s origin : State) (h : History) (pc : BitVec 64) (x : Simd.Snap) (lands : List (BitVec 64) := []) : Prop :=
  ∀ u, BeforeVec fars own E s origin h u → At E pc u → Simd.atSnap origin x u → Sure true plan (fun _ => E) scope fars lands s.regs.SP_EL0 Done h u

/-- The beginning: what `WorksJoint` asks of such a function, after its premises are there. -/
theorem HeapVec.ends {all : List Area} {far : Far} {more : List Far} {Good : (full : Bool) → History → State → Prop} {out : StateSnap} (own : Own) (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
      HeapVec plan E (fun _ => InAreas all) (far :: more) own (fun h t => Simd.Enabled t ∧ Good true h t) s s [] pc ⟨out, IsaWitness.Std.Simd.bank s⟩ lands)
    (noHeap : (far :: more).any (·.outside.allocates) = false := by rfl) :
    Ends true (far :: more) false lands none plan (fun _ => E) s (fun _ => InAreas all) Good := by
  cases lands <;> exact fun enabled low link => (rest low link s ⟨noHeap, .start, .ofWalks (.refl _)⟩ here ⟨snap, rfl, enabled rfl⟩).mono fun _ _ d => ⟨fun _ => d.1, d.2⟩

/-- What was ours all the time since the entry can still be used: for `readOK_after_system` and its like. -/
theorem HeapVec.stays (rest : StaysFor own.leaves s origin → HeapVec plan E scope fars own Done s origin h pc x lands) : HeapVec plan E scope fars own Done s origin h pc x lands :=
  fun u prev => rest prev.stays u prev

/-- A step or a way with vector instructions. -/
theorem HeapVec.step {n : Nat} (path : SimdRecord.Contract plan E (scope h) n pc next (Simd.atSnap origin x) (Simd.atSnap origin y))
    (rest : HeapVec plan E scope fars own Done s origin h next y lands) : HeapVec plan E scope fars own Done s origin h pc x lands := by
  intro u prev here snap
  obtain ⟨v, log, there, snap'⟩ := path u here snap
  exact .own (n := n) (t := v) log (rest v ⟨prev.noHeap, prev.passed.way prev.noHeap (way_vector log), prev.stays⟩ there snap')

/-- Own instructions without vector registers. `ok` is `keeps` of the generated file, `path` a `pathK.body` with its conditions filled in, for every plan with this listing. -/
theorem HeapVec.scalar {base : BitVec 64} {text : Listing.Text} {width : Nat → Nat} {n : Nat} {a z : StateSnap} {v : IsaWitness.Std.Simd.Bank} (l : Layout.Placed plan E base text width)
    (ok : ((List.range text.count).all fun i => SimdRecord.keepsVectors (text.op i)) = true)
    (path : ∀ plan, Layout.Placed plan E base text width → RecordedContractN plan E (scope h) n pc next (atSnap origin a) (atSnap origin z))
    (rest : HeapVec plan E scope fars own Done s origin h next ⟨z, v⟩ lands) : HeapVec plan E scope fars own Done s origin h pc ⟨a, v⟩ lands :=
  .step (SimdRecord.Contract.lift l ok path v) rest

/-- A certified run whose end depends on the way. `fs`: our function, the called one, and all that it reaches. -/
theorem HeapVec.known {fs : List Code} (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true)
    (step : ∀ u, At E pc u → atSnap origin x.core u → ∃ n v next after, Run E n u v ∧ Recorded (onlyIn fs plan) E (scope h) n u v ∧ At E next v ∧ atSnap origin after v ∧
      HeapVec plan E scope fars own Done s origin h next ⟨after, x.v⟩ lands) :
    HeapVec plan E scope fars own Done s origin h pc x lands := by
  intro u prev here snap
  obtain ⟨n, v, next, after, moved, log, there, snap', rest⟩ := step u here snap.1
  exact .own (n := n) (t := v) (SimdRecord.Log.ofScalar moved (recorded_wider log)) (rest v ⟨prev.noHeap, prev.passed.way prev.noHeap (Library.quiet moved), prev.stays⟩ there
    ⟨snap', (show IsaWitness.Std.Simd.bank v = IsaWitness.Std.Simd.bank u from funext moved.vec).trans snap.2.1, SimdRecord.enabledRecorded log (kept_onlyIn loaded kept) snap.2.2⟩)

/-- Over a BL into a function of ours: its instructions follow, up to `HeapVec.back`. -/
theorem HeapVec.into {fs : List Code} (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true) (good : E.Safe) (det : CodeDet E.code) (row : Return.CallRow (onlyIn fs plan) E pc target)
    (rest : HeapVec plan E scope fars own Done s origin h target ⟨Return.link pc x.core, x.v⟩ lands) : HeapVec plan E scope fars own Done s origin h pc x lands :=
  .known loaded kept fun u here snap => by
    obtain ⟨v, ent⟩ := Return.enter (scope := scope h) good det row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
    exact ⟨1, v, target, _, ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, rest⟩

/-- The return of such a function, behind the BL. -/
theorem HeapVec.back {fs : List Code} (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true) (good : E.Safe) (det : CodeDet E.code) (row : Return.RetRow (onlyIn fs plan) E pc) (there : ∃ w, E.code target w)
    (lr : x.core.g[30] = target) (rest : HeapVec plan E scope fars own Done s origin h target x lands) : HeapVec plan E scope fars own Done s origin h pc x lands :=
  .known loaded kept fun _ here snap => by
    obtain ⟨v, moved, stop, after, log⟩ := Return.internal (scope := scope h) good det row there here snap lr
    exact ⟨1, v, target, _, moved, log, stop, after, rest⟩

/-- Our return. `lr`: x30 holds again what it held at the entry. `frame`: so do the lower halves of v8 to v15. -/
theorem HeapVec.finish {base : BitVec 64} {text : Listing.Text} {width : Nat → Nat} {i : Nat} (loaded : Layout.Placed plan E base text width) (good : E.Safe) (det : CodeDet E.code) (ok : Layout.retOK text i = true)
    (low : E.ret.toNat < 2^55) (lr : x.core.g[30] = E.ret) (frame : Simd.Frame (IsaWitness.Std.Simd.bank s) x.v)
    (post : ∀ t, t.regs._PC = E.ret → LowFloats s t → StaysFor own.leaves s origin → Simd.atSnap origin x t → Done h t) : HeapVec plan E scope fars own Done s origin h (Layout.pc base text i) x lands := by
  intro u prev here snap
  have row := Layout.checkedRet loaded ok
  obtain ⟨_, placed⟩ := row.placed
  obtain ⟨t, ret, stop, result, trace⟩ := Recorded.stepReturn (P := scope h) (v := x.core) good det row.code (by rwa [lr]) lr here snap.1 placed
  have all : Simd.atSnap origin x t := SimdRecord.scalarSnap (OSWitness.Standard.v1QuietK 0 0) det row.code (Or.inl ⟨SimdRecord.retNoRaise, SimdRecord.retKeepsControls⟩) here ret snap result
  exact .own (t := t) (SimdRecord.Log.ofScalar ret trace) (.done (post t stop (low_of_frame (all.2.1 ▸ frame)) prev.stays all))

/-- What is known behind a call: `t` is its return, `w` names registers and memory there, and of the vector registers the lower halves of v8 to v15 are as before the call. `More` is whatever else `assume` said of this return, for example `GoesOn` and `Fits`. -/
structure BehindVec (o : Outside) (c : Library.Contract) (E : Env) (own : Own) (h : History) (room : Nat) (x : Simd.Snap) (origin v t : State) (w : StateSnap) : Prop where
  came : Returns o E v t .none own h
  gives : c.Gives v t
  regs : w.g = t.regs.gpr
  mem : w.V = memory t
  after : AfterHeap room x.core (c.Changes v) w
  frame : Simd.Frame x.v (IsaWitness.Std.Simd.bank t)
  stays : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t

variable {k room : Nat} {f : Far} {c : Library.Contract} {More : State → State → Prop}

/-- A function that deals with no blocks takes none and records nothing. -/
theorem noalloc_plain {o : Outside} (no : o.allocates = false) {E : Env} {v t : State} {r : Dealt} (ret : Returns o E v t r own h) : r = .none ∧ ∀ q, ¬ own.Taken h v o q := by
  cases o with
  | quiet => exact ⟨ret.2, fun _ b => b⟩
  | system b =>
    cases b with
    | none => exact ⟨ret.2.2, fun _ b => b⟩
    | gives | takes | moves | told => cases no

/-- The common part of `call` and `blr`: from the first state `v` in the called function on. -/
theorem HeapVec.over {u v : State} (prev : BeforeVec fars own E s origin h u) (hit : fars[k]? = some f) (same : f.own = own) (place : u.regs._PC ∈ f.places .call) (noAlloc : f.outside.allocates = false)
    (go : Goes E f.entry false f.target u v) (log : f.entry.pointer = false → Recorded plan E (scope h) 1 u v) (there : There E f.entry false f.target v)
    (walk : Walks (seeReset origin) (seeReset v)) (link : v.regs.gpr[30] = pc + 4#64) (height : v.regs.SP_EL0 = x.core.sp)
    (reg : ∀ j (hj : j < 31), j ≠ 30 → v.regs.gpr[j] = x.core.g[j]) (mem : ∀ q, Untagged q → memory v q = x.core.V q)
    (bank : IsaWitness.Std.Simd.bank v = x.v) (on : Simd.Enabled v)
    (resume : ∃ w, E.code (pc + 4#64) w) (stack : ByteBudget E s (x.core.sp - BitVec.ofNat 64 room) room) (below : x.core.sp.toNat < s.regs.SP_EL0.toNat) (level : x.core.sp.toNat % 16 = 0)
    (clear : ∀ q, Library.Lent room x.core q → ¬ own.whole q) (within : own.Within h)
    (assume : StaysFor own.leaves s v → Owed E s f.entry .call f.target room v → Answers f.mayEnd f.outside false .call c E room v own h ∧ ∀ t, Returns f.outside E v t .none own h → More v t)
    (still : ∀ t, c.Gives v t → Simd.Enabled v → Simd.Enabled t)
    (rest : ∀ t w, BehindVec f.outside c E own h room x origin v t w → More v t → HeapVec plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) ⟨w, IsaWitness.Std.Simd.bank t⟩ lands) :
    Sure true plan (fun _ => E) scope fars lands s.regs.SP_EL0 Done h u := by
  have stays : StaysFor own.leaves s v := prev.stays.trans (.ofWalks walk)
  obtain ⟨behaves, more⟩ := assume stays
    ⟨there, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact resume, by rw [height]; exact stays.budget stack fun q b => .inl (clear q b), by rw [height]; exact level⟩
  refine Sure.into (how := .call) hit (by decide) place go log (height ▸ below) (by rw [same]; exact behaves.some) ?_
  intro t record ret
  have passed := prev.passed.back (how := .call) hit (by decide) place go ret
  rw [same] at ret
  obtain ⟨rfl, free⟩ := noalloc_plain noAlloc ret
  obtain ⟨ready, back⟩ := kept_system (behaves.each t .none ret)
  have milder : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) v t := back.stays.weaken fun q => Or.imp_left fun no => ⟨no, free q⟩
  have continue_ : StaysFor own.leaves s t := stays.trans (milder.weaken fun q => Or.imp_left fun no b => no (within q b))
  let w : StateSnap := ⟨t.regs.gpr, x.core.sp, none, memory t⟩
  refine rest t w ⟨ret, back.gives, rfl, rfl, ⟨rfl, ?_, ?_⟩, bank ▸ frame_of_low back.float, (StaysFor.ofWalks walk).trans milder⟩ (more t ret) t
    ⟨prev.noHeap, passed, continue_⟩ (link ▸ ready) ⟨⟨.refl _, rfl, back.sp.trans height, trivial, fun _ _ => rfl⟩, rfl, still t back.gives on⟩
  · exact fun j hj ge ne => (back.saved j hj ge ne).trans (reg j hj ne)
  · intro q low has no far
    have atV : memory v q = x.core.V q := mem q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far

/-- Over a BL to an assumed function, `quiet` or `.system .none`, from any depth: `x.core.sp` is the stack pointer at the BL, wherever that is below our entry's. `assume` is `Assumption.Holds` for this place; `rest` holds for EVERY return that may come. `fs`: the function that contains the BL is among them. -/
theorem HeapVec.call {fs : List Code} {targets : List (BitVec 64)} {distance : Nat} (loaded : Claim.Loaded plan E fs) (kept : vectorsKept fs = true) (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site (onlyIn fs plan) E targets s pc target room x.core) (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target) (same : f.own = own) (place : pc ∈ f.places .call)
    (noAlloc : f.outside.allocates = false) (clear : ∀ q, Library.Lent room x.core q → ¬ own.whole q) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      Answers f.mayEnd f.outside false .call c E room v own h ∧ ∀ t, Returns f.outside E v t .none own h → More v t)
    (owes : ∀ v, PathCall.Entry E target pc origin x.core v → IsaWitness.Std.Simd.bank v = x.v → c.Owes room E v)
    (still : ∀ v t, c.Gives v t → Simd.Enabled v → Simd.Enabled t)
    (rest : ∀ v t w, PathCall.Entry E target pc origin x.core v → IsaWitness.Std.Simd.bank v = x.v → BehindVec f.outside c E own h room x origin v t w → More v t →
      HeapVec plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) ⟨w, IsaWitness.Std.Simd.bank t⟩ lands) :
    HeapVec plan E scope fars own Done s origin h pc x lands := by
  intro u prev here snap
  obtain ⟨v, ent⟩ := Return.enter (scope := scope h) good det site.row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.1.2⟩⟩
  have ev : PathCall.Entry E target pc origin x.core v := .ofEntered (u := u) ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have calls : Library.Calls E target u v := ⟨ent.run, ent.cursor, by rw [link, here.1]⟩
  have bank : IsaWitness.Std.Simd.bank v = x.v := (show IsaWitness.Std.Simd.bank v = IsaWitness.Std.Simd.bank u from funext ent.run.vec).trans snap.2.1
  refine HeapVec.over (More := More) prev hit same (by rw [here.1]; exact place) noAlloc (by rw [entry, aim]; exact calls) (fun _ => recorded_wider ent.log) (by rw [entry, aim]; exact ent.cursor)
    ev.snap.1 link ent.snap.2.2.1 (fun j hj ne => ?_) ent.snap.2.2.2.2 bank (SimdRecord.enabledRecorded ent.log (kept_onlyIn loaded kept) snap.2.2) site.resume site.stack site.below site.level clear within
    (fun stays owed => ?_) (still v) (fun t w => rest v t w ev bank)
  · simp only [ent.snap.2.1]
    exact Return.link_arg pc _ ⟨j, hj⟩ ne
  · rw [entry, aim] at owed
    exact assume v ⟨u, prev.passed, here, calls, stays⟩ owed (owes v ev bank)

/-- The same through a pointer or a variable that holds one: BLR. `there`: code stands at the target. -/
theorem HeapVec.blr {targets : List (BitVec 64)} {rn : BitVec 5} (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room x.core) (there : ∃ w, E.code target w) (ok : SimdRecord.keepsVectors (.blr ⟨rn⟩) = true)
    (hit : fars[k]? = some f) (entry : f.entry.pointer = true) (aim : f.target = target) (same : f.own = own) (place : pc ∈ f.places .call)
    (noAlloc : f.outside.allocates = false) (clear : ∀ q, Library.Lent room x.core q → ¬ own.whole q) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s f.entry .call pc target h v → Owed E s f.entry .call target room v → c.Owes room E v →
      Answers f.mayEnd f.outside false .call c E room v own h ∧ ∀ t, Returns f.outside E v t .none own h → More v t)
    (owes : ∀ v, Through.Came E target pc origin x.core v → IsaWitness.Std.Simd.bank v = x.v → c.Owes room E v)
    (still : ∀ v t, c.Gives v t → Simd.Enabled v → Simd.Enabled t)
    (rest : ∀ v t w, Through.Came E target pc origin x.core v → IsaWitness.Std.Simd.bank v = x.v → BehindVec f.outside c E own h room x origin v t w → More v t →
      HeapVec plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) ⟨w, IsaWitness.Std.Simd.bank t⟩ lands) :
    HeapVec plan E scope fars own Done s origin h pc x lands := by
  intro u prev here snap
  obtain ⟨v, calls, walk, regs, height, mem⟩ := Through.stepBlr good det site.code there site.hrn site.reg here snap.1
  have ev : Through.Came E target pc origin x.core v := ⟨calls.there, walk, regs, height, mem⟩
  have bank : IsaWitness.Std.Simd.bank v = x.v := (show IsaWitness.Std.Simd.bank v = IsaWitness.Std.Simd.bank u from funext calls.step.vec).trans snap.2.1
  have go : Goes E f.entry false target u v := by
    revert entry; cases f.entry with
    | at_ => exact fun no => by cases no
    | behind | behindVar => exact fun _ => calls
  have landed : There E f.entry false target v := by
    revert entry; cases f.entry with
    | at_ => exact fun no => by cases no
    | behind | behindVar => exact fun _ => calls.there
  exact HeapVec.over (More := More) prev hit same (by rw [here.1]; exact place) noAlloc (aim ▸ go) (fun no => by rw [entry] at no; cases no) (aim ▸ landed)
    walk ev.link height ev.reg mem bank (branch_enabled (op := .blr ⟨rn⟩) det site.code ok here calls.step snap.2.2) site.resume site.stack site.below site.level clear within
    (fun stays owed => assume v ⟨u, prev.passed, here, go, stays⟩ (aim ▸ owed) (owes v ev bank)) (still v) (fun t w => rest v t w ev bank)

/-- What `Assumption.contract` says to a function with `Vectors.used`: this is `still` in `HeapVec.call` and `HeapVec.blr`. -/
theorem Assumption.stillOn {a : Assumption} {value : a.says.Model} {signs library allocates threadKept : Bool} {outside : Outside} {base : BitVec 64} (v t : State)
    (gives : (a.contract value ⟨signs, .used, library, outside, allocates, [], threadKept⟩ base own h).Gives v t) (on : Simd.Enabled v) : Simd.Enabled t := by
  cases threadKept with
  | false => exact gives.2.2.1 on
  | true => exact gives.2.2.1.1 on

/-- The assumption of the claim about this function, as `assume` in `HeapVec.call` and `HeapVec.blr` wants it, for each place `d` where it is called. `More` is here all that the claim says of a return besides the contract: how the library's memory goes on, and that the answer fits. -/
theorem Assumption.Holds.assume {a : Assumption} {value : a.says.Model} {library threadKept : Bool} {base : BitVec 64} {fs : List Code} {touch : History → BitVec 64 → Prop} {k d : Nat}
    (holds : a.Holds value ⟨false, .used, library, .system .none, false, [], threadKept⟩ base own E s fs fars touch k) (some : a.entry.start base s ≠ 0#64) (listed : d ∈ a.calls) (at_ : pc = base + BitVec.ofNat 64 d) :
    ∀ v, Comes (.system .none) fars own E s a.entry .call pc (a.entry.start base s) h v → Owed E s a.entry .call (a.entry.start base s) a.room v →
      (a.contract value ⟨false, .used, library, .system .none, false, [], threadKept⟩ base own h).Owes a.room E v →
      Answers a.says.mayEnd a.outside false .call (a.contract value ⟨false, .used, library, .system .none, false, [], threadKept⟩ base own h) E a.room v own h ∧
        ∀ t, Returns a.outside E v t .none own h → own.GoesOn h ⟨k, v, t, .none⟩ a.outside ∧ a.says.Fits base own h v t .none value := by
  subst at_
  intro v comes owed due
  obtain ⟨behaves, more⟩ := (holds some).2.2 .call d listed h v comes owed due nofun
  exact ⟨behaves, fun t => more t .none⟩

/-- In a header without an allocator the library's memory is the same for every history. -/
theorem Own.within_steady (lasts : own.Steady) (starts : own.Starts []) (h : History) : own.Within h := fun q => (own.steady lasts starts h q).mp
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
