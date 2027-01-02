/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeapRules
import CertiFFI.Card.Entry.CallSafety.LibraryRest

/-! Rules for a call of an assumed function that may make system calls (`outside := .system .none`), in a header without malloc and free. Own memory and the stack guard read as before
after such a call, if they lie outside of the C library's own memory and of the called function's stack. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : History → BitVec 64 → Prop}
  {fars : List Far} {own : Own} {Done : History → State → Prop}
  {s origin : State} {h : History} {pc target : BitVec 64} {out : StateSnap}

/-- Start a `HeapRest` proof for a header with assumed functions, no exits, no landings,
and no vector registers. -/
theorem heapRest_ends {all : List Area} {far : Far} {more : List Far}
    {Good : (full : Bool) → History → State → Prop}
    (own : Own) (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
      HeapRest plan E (fun _ => InAreas all) (far :: more) own (Good true) s s [] pc out) :
    Ends false (far :: more) false [] none plan (fun _ => E) s (fun _ => InAreas all) Good :=
  fun _ low link => ((rest low link).start here snap).mono fun _ _ d => ⟨nofun, d⟩

/-- Run own instructions in `HeapRest` when no assumed function allocates (`NoFar` is not needed). -/
theorem heapRest_own {next : BitVec 64} {after : StateSnap} {n : Nat}
    (noHeap : fars.any (·.outside.allocates) = false)
    (path : RecordedContractN plan E (scope h) n pc next (atSnap origin out) (atSnap origin after))
    (rest : HeapRest plan E scope fars own Done s origin h next after) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, moved, there, snap', log⟩ := path u here snap
  exact .own (n := n) (t := v) ⟨moved, .inl log⟩
    (rest v ⟨prev.passed.way noHeap (Library.quiet moved), low_trans prev.floats (low_run moved), prev.stays⟩
      there snap')

/-- Expose `StaysFor own.leaves s origin` inside `HeapRest`. -/
theorem heapRest_stays
    (rest : StaysFor own.leaves s origin → HeapRest plan E scope fars own Done s origin h pc out) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  fun u prev => rest prev.stays u prev

/-- `heapRest_call_system`, also for a function that may end the program (`mayEnd`): then only what holds at each return is asked of the assumption. After each return all goes on as there. -/
theorem heapRest_call_systemMay {k distance room : Nat} {f : Far} {c : Library.Contract}
    {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (sys : f.outside = .system .none) (same : f.own = own) (place : pc ∈ f.places .call)
    (lasts : own.Steady) (starts : own.Starts [])
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      Answers f.mayEnd (.system .none) false .call c E room v own h)
    (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v)
    (rest : ∀ v t w, PathCall.Entry E target pc origin out v → c.Gives v t →
      w.g = t.regs.gpr → w.V = memory t → AfterHeap room out (c.Changes v) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, ent⟩ := Return.enter (scope := scope h) good det site.row
    ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry E target pc origin out v := .ofEntered (u := u)
    ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have height : v.regs.SP_EL0 = out.sp := ent.snap.2.2.1
  have calls : Library.Calls E target u v := ⟨ent.run, ent.cursor, by rw [link, here.1]⟩
  have go : Goes E f.entry false f.target u v := by rw [entry, aim]; exact calls
  have stays : StaysFor own.leaves s v := prev.stays.trans (.ofWalks ev.snap.1)
  have behaves := assume v ⟨u, prev.passed, here, calls, stays⟩
    ⟨ent.cursor, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume,
     by rw [height]; exact stays.budget site.stack fun q b => .inl (clear q b),
     by rw [height]; exact site.level⟩ (owes v ev)
  have atPlace : u.regs._PC ∈ f.places .call := by rw [here.1]; exact place
  refine Sure.into (how := .call) hit (by decide) atPlace go (fun _ => ent.log)
    (height ▸ site.below) (by rw [sys, same]; exact behaves.some) ?_
  intro t record ret
  have passed := prev.passed.back (how := .call) hit (by decide) atPlace go ret
  rw [sys, same] at ret
  obtain rfl : record = Dealt.none := ret.2.2
  obtain ⟨ready, back⟩ := kept_system (behaves.each t .none ret)
  have continue_ : StaysFor own.leaves s t := stays.trans (back.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun b => no ((own.steady lasts starts h q).mp b), nofun⟩
    · exact .inr err))
  let w : StateSnap := ⟨t.regs.gpr, out.sp, none, memory t⟩
  refine rest v t w ev back.gives rfl rfl ⟨rfl, ?_, ?_⟩ t
    ⟨passed, low_trans (low_trans prev.floats (low_run ent.run)) back.float, continue_⟩
    (link ▸ ready) ⟨.refl _, rfl, back.sp.trans height, trivial, fun _ _ => rfl⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    rw [ent.snap.2.1]
    exact Return.link_arg pc out ⟨j, hj⟩ ne
  · intro q low has no far
    have atV : memory v q = out.V q := ent.snap.2.2.2.2 q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far

/-- Direct `BL` call to any assumed function with `outside := .system .none`,
in a header without an allocator (`own.Steady` and `own.Starts []` replace `own.Tidy` and `own.Within`). -/
theorem heapRest_call_system {k distance room : Nat} {f : Far} {c : Library.Contract}
    {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (sys : f.outside = .system .none) (same : f.own = own) (place : pc ∈ f.places .call)
    (lasts : own.Steady) (starts : own.Starts [])
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      Behaves (.system .none) false .call c E room v own h)
    (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v)
    (rest : ∀ v t w, PathCall.Entry E target pc origin out v → c.Gives v t →
      w.g = t.regs.gpr → w.V = memory t → AfterHeap room out (c.Changes v) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  heapRest_call_systemMay good det site hit entry aim sys same place lasts starts clear (fun v came owed due => (assume v came owed due).answers) owes rest

/-- A quiet call in a function that also makes system calls. -/
theorem heapRest_call_quiet {k distance room : Nat} {f : Far} {c : Library.Contract}
    {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (sys : f.outside = .quiet) (same : f.own = own) (place : pc ∈ f.places .call)
    (lasts : own.Steady) (starts : own.Starts [])
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      Behaves .quiet false .call c E room v own h)
    (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v)
    (rest : ∀ v t w, PathCall.Entry E target pc origin out v → c.Gives v t →
      w.g = t.regs.gpr → w.V = memory t → AfterHeap room out (c.Changes v) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, ent⟩ := Return.enter (scope := scope h) good det site.row
    ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry E target pc origin out v := .ofEntered (u := u)
    ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have height : v.regs.SP_EL0 = out.sp := ent.snap.2.2.1
  have calls : Library.Calls E target u v := ⟨ent.run, ent.cursor, by rw [link, here.1]⟩
  have go : Goes E f.entry false f.target u v := by rw [entry, aim]; exact calls
  have stays : StaysFor own.leaves s v := prev.stays.trans (.ofWalks ev.snap.1)
  have behaves := assume v ⟨u, prev.passed, here, calls, stays⟩
    ⟨ent.cursor, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume,
     by rw [height]; exact stays.budget site.stack fun q b => .inl (clear q b),
     by rw [height]; exact site.level⟩ (owes v ev)
  have atPlace : u.regs._PC ∈ f.places .call := by rw [here.1]; exact place
  refine .far (how := .call) hit (by decide) atPlace go (fun _ => ent.log)
    (height ▸ site.below) (by rw [sys, same]; exact behaves.1) ?_
  intro t record ret
  have passed := prev.passed.back (how := .call) hit (by decide) atPlace go ret
  rw [sys, same] at ret
  obtain rfl : record = Dealt.none := ret.2
  obtain ⟨ready, back⟩ := kept_system (behaves.2 t .none ret)
  have continue_ : StaysFor own.leaves s t := stays.trans (back.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun b => no ((own.steady lasts starts h q).mp b), nofun⟩
    · exact .inr err))
  let w : StateSnap := ⟨t.regs.gpr, out.sp, none, memory t⟩
  refine rest v t w ev back.gives rfl rfl ⟨rfl, ?_, ?_⟩ t
    ⟨passed, low_trans (low_trans prev.floats (low_run ent.run)) back.float, continue_⟩
    (link ▸ ready) ⟨.refl _, rfl, back.sp.trans height, trivial, fun _ _ => rfl⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    rw [ent.snap.2.1]
    exact Return.link_arg pc out ⟨j, hj⟩ ne
  · intro q low has no far
    have atV : memory v q = out.V q := ent.snap.2.2.2.2 q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far

/-- Direct `BL` call to an assumed function that hands out and takes back no memory, whether it makes system calls or not.
More general than the two rules above: it asks only `own.Within h`, so it should also fit a call beside `malloc` or `free` in one function. In return the caller shows `own.GoesOn` for this call.
Nobody has used it yet in a function with `malloc`; so far only in one without an allocator. -/
theorem heapRest_call_noalloc {k distance room : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (place : pc ∈ f.places .call)
    (noAlloc : f.outside.allocates = false)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v)
    (rest : ∀ v t w, PathCall.Entry E target pc origin out v → c.Gives v t →
      own.GoesOn h ⟨k, v, t, .none⟩ f.outside → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room out (c.Changes v) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, ent⟩ := Return.enter (scope := scope h) good det site.row
    ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
  have ev : PathCall.Entry E target pc origin out v := .ofEntered (u := u)
    ⟨ent.run, ent.log, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.bl⟩
  have link : v.regs.gpr[30] = pc + 4#64 := by rw [ent.snap.2.1, Return.link_lr]
  have height : v.regs.SP_EL0 = out.sp := ent.snap.2.2.1
  have calls : Library.Calls E target u v := ⟨ent.run, ent.cursor, by rw [link, here.1]⟩
  have go : Goes E f.entry false f.target u v := by rw [entry, aim]; exact calls
  have stays := prev.stays.trans (.ofWalks ev.snap.1)
  have due := owes v ev
  obtain ⟨behaves, update⟩ := assume v ⟨u, prev.passed, here, calls, stays⟩
    ⟨ent.cursor, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume,
     by rw [height]; exact stays.budget site.stack fun q b => .inl (clear q b),
     by rw [height]; exact site.level⟩ due
  have atPlace : u.regs._PC ∈ f.places .call := by rw [here.1]; exact place
  refine .far (how := .call) hit (by decide) atPlace go (fun _ => ent.log)
    (height ▸ site.below) (by rw [same]; exact behaves.1) ?_
  intro t record ret
  have passed := prev.passed.back (how := .call) hit (by decide) atPlace go ret
  rw [same] at ret
  obtain rfl : record = Dealt.none := by
    revert ret noAlloc
    cases f.outside with
    | quiet => exact fun _ r => r.2
    | system b => cases b with
      | none => exact fun _ r => r.2.2
      | _ => intro no; cases no
  obtain ⟨ready, back⟩ := kept_system (behaves.2 t .none ret)
  have notTaken : ∀ q, ¬ own.Taken h v f.outside q := by
    cases e : f.outside with
    | quiet => intro q h; exact h
    | system b =>
      rw [e] at noAlloc
      cases b with
      | none => intro q h; exact h
      | gives | takes | moves | told => cases noAlloc
  have continue_ : StaysFor own.leaves s t := stays.trans (back.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun b => no (within _ b), notTaken q⟩
    · exact .inr err))
  let w : StateSnap := ⟨t.regs.gpr, out.sp, none, memory t⟩
  refine rest v t w ev back.gives (update t .none ret) rfl rfl ⟨rfl, ?_, ?_⟩ t
    ⟨passed, low_trans (low_trans prev.floats (low_run ent.run)) back.float, continue_⟩
    (link ▸ ready) ⟨.refl _, rfl, back.sp.trans height, trivial, fun _ _ => rfl⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    rw [ent.snap.2.1]
    exact Return.link_arg pc out ⟨j, hj⟩ ne
  · intro q low has no far
    have atV : memory v q = out.V q := ent.snap.2.2.2.2 q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far

/-- Direct `BL` call to any described function `d` with `outside := .system .none`,
at a fixed distance `distance` from `base`, in a header without an allocator and without PAC signing. -/
theorem heapRest_call_described {k distance room callDist : Nat}
    {calls jumps inner keeps : List Nat}
    {d : Described} {model : d.Model} {vectors : Vectors} {lib kept : Bool}
    {base : BitVec 64} {fs : List Code} {touch : History → BitVec 64 → Prop}
    {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (targetNe : base + BitVec.ofNat 64 distance ≠ 0#64)
    (inCalls : callDist ∈ calls)
    (pcEq : pc = base + BitVec.ofNat 64 callDist)
    (site : Library.Site plan E targets s pc (base + BitVec.ofNat 64 distance) room out)
    (holds : (⟨.at_ distance, room, calls, jumps, inner, keeps, .system .none, .described d, []⟩ : Assumption).Holds
      model ⟨false, vectors, lib, .system .none, false, [], kept⟩ base own E s fs fars touch k)
    (hit : fars[k]? = some ((⟨.at_ distance, room, calls, jumps, inner, keeps, .system .none, .described d, []⟩ : Assumption).far base own s))
    (lasts : own.Steady) (starts : own.Starts [])
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (owes : ∀ v, PathCall.Entry E (base + BitVec.ofNat 64 distance) pc origin out v →
      (d.contract model lib base own h).Owes room E v)
    (rest : ∀ v t w, PathCall.Entry E (base + BitVec.ofNat 64 distance) pc origin out v →
      (d.contract model lib base own h).Gives v t →
      (∀ r ∈ keeps, ∀ hr : r < 31, t.regs.gpr[r] = v.regs.gpr[r]) →
      w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room out ((d.contract model lib base own h).Changes v) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  let a : Assumption := ⟨.at_ distance, room, calls, jumps, inner, keeps, .system .none, .described d, []⟩
  let us : Caller := ⟨false, vectors, lib, .system .none, false, [], kept⟩
  have hplace : pc ∈ (a.far base own s).places .call := by
    rw [pcEq]
    exact List.mem_map.mpr ⟨callDist, inCalls, rfl⟩
  have assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc (base + BitVec.ofNat 64 distance) h v →
      Owed E s (.at_ distance) .call (base + BitVec.ofNat 64 distance) room v →
      (a.contract model us base own h).Owes room E v →
      Answers d.mayEnd (.system .none) false .call (a.contract model us base own h) E room v own h := by
    intro v comes owed due
    have hmain := (holds targetNe).2.2 .call callDist inCalls h v (pcEq ▸ comes) owed due nofun
    exact hmain.1
  refine heapRest_call_systemMay good det site hit rfl rfl rfl rfl hplace lasts starts clear assume
    (fun v ev => ⟨owes v ev, trivial⟩) ?_
  intro v t w ev gives wg wV after
  have after' : AfterHeap room out ((d.contract model lib base own h).Changes v) w :=
    ⟨after.sp, after.saved, fun q low has no far => after.same q low has (fun hc => hc.elim no nofun) far⟩
  exact rest v t w ev gives.1 gives.2.1 wg wV after'

/-- A described function whose blocks, arrays, and variables are all read-only
can only change bytes of `own.bytes h`. -/
theorem described_changes_readOnly {d : Described} {model : d.Model} {lib : Bool}
    {base : BitVec 64} {v : State} {q : BitVec 64}
    (hBlocks : ∀ b ∈ d.blocks, b.use = .read)
    (hArrays : ∀ a ∈ d.arrays, a.use = .read)
    (hVars : ∀ x ∈ d.vars, x.written = false)
    (hc : (d.contract model lib base own h).Changes v q) :
    own.bytes h q := by
  rcases hc with ⟨_, inOwn⟩ | ⟨E', m, _, a, ha, hwr, _⟩
  · exact inOwn
  · exfalso
    have notBlock : ∀ (bs : List Block) (xs : Ins bs), (∀ b ∈ bs, b.use = .read) →
        ∀ a ∈ Memory.areas v bs xs, a.written = false := by
      intro bs
      induction bs with
      | nil => intro _ _ a ha; cases ha
      | cons b bs ih =>
        intro xs hb a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · have hr := hb b (List.mem_cons_self ..)
          simp [hr, Use.writes]
        · exact ih xs.2 (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')) a ha'
    have notArray : ∀ (as_ : List ArrayArg) (ys : Rows as_), (∀ ar ∈ as_, ar.use = .read) →
        ∀ a ∈ arrayAreas v as_ ys, a.written = false := by
      intro as_
      induction as_ with
      | nil => intro _ _ a ha; cases ha
      | cons ar as_ ih =>
        intro ys har a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · have hr := har ar (List.mem_cons_self ..)
          simp [hr, Use.writes]
        · exact ih ys.2 (fun ar' har' => har ar' (List.mem_cons_of_mem _ har')) a ha'
    have notCoded : ∀ (cs : List CodedArg) (xs : Codes cs),
        ∀ a ∈ codedAreas v cs xs, a.written = false := by
      intro cs
      induction cs with
      | nil => intro _ a ha; cases ha
      | cons c cs ih =>
        intro xs a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · exact ih xs.2 a ha'
    have notVar : ∀ (vs : List Variable), (∀ x ∈ vs, x.written = false) →
        ∀ a ∈ variableAreas base vs, a.written = false := by
      intro vs hvs a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact hvs x hx
    simp only [Described.areas, List.mem_append] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact absurd (notBlock d.blocks m.blocks hBlocks a ha) (by rw [hwr]; decide)
    · exact absurd (notArray d.arrays m.arrays hArrays a ha) (by rw [hwr]; decide)
    · exact absurd (notCoded d.coded m.coded a ha) (by rw [hwr]; decide)
    · exact absurd (notVar d.vars hVars a ha) (by rw [hwr]; decide)

/-- Re-establish `ReadOK origin V p k x` after a `.system .none` call for any read-only memory
(such as the guard slot, the guard itself, or a constant table) that lies outside `own.whole`
and outside the stack of size `stackSize`. -/
theorem readOK_after_system {p : BitVec 64} {k stackSize : Nat} {x : BitVec (k * 8)} {V : Bytes}
    (init : ReadOK s (memory s) p k x)
    (stays : StaysFor own.leaves s origin)
    (far : ∀ q, Untagged q → (memory s q).isSome = true → ¬ own.whole q →
      ¬ Library.Stack stackSize s q → V q = memory s q)
    (notOwn : ∀ i < k, ¬ own.whole (p + BitVec.ofNat 64 i))
    (notStack : ∀ i < k, ¬ Library.Stack stackSize s (p + BitVec.ofNat 64 i)) :
    ReadOK origin V p k x := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, init.low⟩
  · have old := init.bytes j hj
    have has : (memory s (p + BitVec.ofNat 64 j)).isSome = true := by rw [old]; rfl
    exact (far _ (heap_low init.low hj) has (notOwn j hj) (notStack j hj)).trans old
  · exact stays.normal _ (.inl (notOwn j hj)) (init.normal j hj)

/-- Packing the 8 bytes of `bytes8 x` recovers `x`. -/
theorem constant_word_bytes8 (at_ : Nat) (x : BitVec 64) :
    (Constant.mk at_ (bytes8 x)).word 0 8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbyte : i / 8 < 8 := by omega
  have hbit : i % 8 < 8 := Nat.mod_lt i (by decide)
  have h1 := Versions.pack_byte (fun j => (bytes8 x)[0 + j]?.getD 0) (i := i / 8) (n := 8) hbyte
  have h2 := congrArg (fun b => b.getLsbD (i % 8)) h1
  simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at h2
  change ((Constant.mk at_ (bytes8 x)).word 0 8).getLsbD i = x.getLsbD i
  unfold Constant.word
  rw [h2, Nat.zero_add]
  have hlen : (bytes8 x).length = 8 := by simp [bytes8]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [bytes8, List.getElem_map, List.getElem_range, BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega]

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
