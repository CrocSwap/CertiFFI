/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeapRules
import CertiFFI.Card.Entry.CallSafety.ThroughRules
/-! Proof rules for functions with allocators: transport of access and `Usable`, and filled-in
call rules for `strlen`, `memcpy`, `malloc`, `calloc`, `realloc`, and `free` (START.md part C).
A proof made with these rules is CONDITIONAL on the assumptions in the header. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (untagged_at)
open CertiFFI.Card.Entry.CallSafety.Claim.Library.C (NoZero)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (InFoot InFootX Untagged TagEq)
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {s t u v d origin : State} {E : Env} {plan : AccessPlan} {own : Own}
  {scope : History → BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop}
  {h : History} {out w : StateSnap} {pc target q : BitVec 64} {n room F : Nat}

/-! ## Access, `Usable`, source and destination helpers -/

/-- Expose `StaysFor own.leaves s origin` at any point in a `HeapRest` continuation. -/
theorem HeapRest.stays
    (rest : StaysFor own.leaves s origin →
      HeapRest plan E scope fars own Done s origin h pc out) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  fun u prev => rest prev.stays u prev

/-- `StaysFor` carries `Usable` across a call whenever the block's bytes remain readable. -/
theorem StaysFor.usable {p : BitVec 64}
    (stay : StaysFor (Claim.bytes p n) s t) (ok : Usable s p n)
    (present : ∀ i < n, (memory t (p + BitVec.ofNat 64 i)).isSome = true) :
    Usable t p n := by
  refine ⟨⟨⟨ok.read.low, fun i hi => stay.normal _ ⟨i, hi, rfl⟩ (ok.read.normal i hi)⟩, present⟩, ?_⟩
  intro i hi
  apply stay.write (p + BitVec.ofNat 64 i) 1 _ (ok.write i hi)
  intro j hj
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  exact ⟨i, hi, by rw [BitVec.add_zero]⟩

/-- Own steps (`Walks` on page tables) carry `Usable` whenever the block's bytes remain readable. -/
theorem Walks.usable {p : BitVec 64}
    (walk : Walks (seeReset s) (seeReset t)) (ok : Usable s p n)
    (present : ∀ i < n, (memory t (p + BitVec.ofNat 64 i)).isSome = true) :
    Usable t p n :=
  (StaysFor.ofWalks walk).usable ok present

/-- A `Usable` block whose bytes lie in `E.writes`, off the callee's stack and outside `own.bytes h`,
is a valid `Library.C.Dest` for `memcpy`/`memmove`/`memset`. -/
theorem Usable.dest {p : BitVec 64}
    (ok : Usable origin p n) (some : p ≠ 0#64)
    (inW : ∀ q, Claim.bytes p n q → CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed E.writes q)
    (clear : ∀ i < n, ¬ Library.Lent room out (p + BitVec.ofNat 64 i))
    (away : ∀ i < n, ¬ own.bytes h (p + BitVec.ofNat 64 i)) :
    Library.C.Dest (own.bytes h) E origin room out p n := by
  refine ⟨some, ⟨ok.read.low, fun i hi => ⟨⟨ok.write i hi, ?_⟩, ?_⟩, clear⟩, away⟩
  · intro q hq
    obtain ⟨j, hj, htag⟩ := hq
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [BitVec.add_zero] at htag
    obtain ⟨y, hy, hty⟩ := inW (p + BitVec.ofNat 64 i) ⟨i, hi, rfl⟩
    exact ⟨y, hy, htag.trans hty⟩
  · intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [BitVec.add_zero]
    exact ok.read.normal i hi

/-- A caller string or byte array that was `Lent` at entry `s` remains a valid `Library.C.Source`
at `origin` after calls with system calls, using `StaysFor own.leaves s origin`. -/
theorem source_after_heap {p : BitVec 64} {xs : List (BitVec 8)}
    (lent : Library.C.Lent own.whole (F + room) s p xs)
    (stays : StaysFor own.leaves s origin)
    (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (far : ∀ q, Untagged q → (memory s q).isSome = true → ¬ own.whole q →
      ¬ Library.Stack (F + room) s q → out.V q = memory s q)
    (within : own.Within h) :
    Library.C.Source (own.bytes h) origin room out p xs := by
  refine ⟨lent.some, ⟨lent.area.low, fun i hi => ?_, fun i hi bad => lent.area.clear i hi (Library.lent_in sp bad)⟩,
    fun i hi lib => lent.away i hi (within _ lib)⟩
  have rd := lent.area.read i hi
  refine ⟨fun j hj => ?_, fun j hj => ?_, rd.low⟩
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    have old := rd.bytes 0 (by decide)
    rw [BitVec.add_zero] at old ⊢
    have low : Untagged (p + BitVec.ofNat 64 i) := heap_low lent.area.low hi
    exact (far _ low (by rw [old]; rfl) (lent.away i hi) (lent.area.clear i hi)).trans old
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [BitVec.add_zero]
    have norm := rd.normal 0 (by decide)
    rw [BitVec.add_zero] at norm
    exact stays.normal _ (.inl (lent.away i hi)) norm

/-! ## Generic call rule exposing `BackSystem.stays` -/

/-- `c` matches the library contract `b` plus block obligations and `Taken` changes for `o`. -/
structure Says.IsWith (c b : Library.Contract) (own : Own) (h : History) (o : Outside) (v : State) : Prop where
  owes : ∀ room E, b.Owes room E v → own.OwesBlock h v o → c.Owes room E v
  gives : ∀ d, c.Gives v d → b.Gives v d
  changes : ∀ q, c.Changes v q → b.Changes v q ∨ own.Taken h v o q

theorem Says.IsWith.ofAssumption {a : Assumption} (model : a.says.Model) (us : Caller)
    (base : BitVec 64) (own : Own) (h : History) (v : State) :
    Says.IsWith (a.contract model us base own h) (a.says.contract us.library base own h model) own h a.outside v :=
  ⟨fun _ _ due blk => ⟨due, blk⟩, fun _ gave => gave.1, fun _ hit => hit⟩

/-- `HeapRest.callTells`, also for a function that may end the program (`mayEnd`): then only what holds at each return is asked of the assumption. After each return all goes on as there. -/
theorem HeapRest.callTellsMay {Also : State → State → Dealt → Prop} {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Answers f.mayEnd f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside ∧ Also v t record)
    (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v ∧
      own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q →
        own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, PathCall.Entry E target pc origin out v → c.Gives v t →
      own.GoesOn h ⟨k, v, t, record⟩ f.outside → Also v t record → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room out (c.Changes v) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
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
  obtain ⟨due, block, changes⟩ := owes v ev
  obtain ⟨behaves, update⟩ := assume v ⟨u, prev.passed, here, calls, stays⟩
    ⟨ent.cursor, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume,
     by rw [height]; exact stays.budget site.stack fun q b => .inl (clear q b),
     by rw [height]; exact site.level⟩ due changes
  have atPlace : u.regs._PC ∈ f.places .call := by rw [here.1]; exact place
  refine Sure.into (how := .call) hit (by decide) atPlace go (fun _ => ent.log)
    (height ▸ site.below) (by rw [same]; exact behaves.some) ?_
  intro t record ret
  have passed := prev.passed.back (how := .call) hit (by decide) atPlace go ret
  rw [same] at ret
  obtain ⟨ready, back⟩ := kept_system (behaves.each t record ret)
  have continue_ : StaysFor own.leaves s t := stays.trans (back.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun b => no (within _ b), fun b => no (block.taken_whole d b)⟩
    · exact .inr err))
  have stepStays := (StaysFor.ofWalks ev.snap.1).trans back.stays
  let w : StateSnap := ⟨t.regs.gpr, out.sp, none, memory t⟩
  refine rest v t record w ev back.gives (update t record ret).1 (update t record ret).2 rfl rfl ⟨rfl, ?_, ?_⟩ stepStays t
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

/-- `HeapRest.callStays`, for an assumption that says one thing more of each return: `Also`. With `Also := fun v t r => a.says.Fits base own h v t r value` the caller hears which blocks a function with `.told` handed out or took back, and the ONE answer of its model that fits them.
It also hands the caller `StaysFor` from `origin` to `t` for every byte
outside `own.bytes h` and `own.Taken` (or in `errno`), so live blocks keep `Usable` across calls. -/
theorem HeapRest.callTells {Also : State → State → Dealt → Prop} {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside ∧ Also v t record)
    (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v ∧
      own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q →
        own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, PathCall.Entry E target pc origin out v → c.Gives v t →
      own.GoesOn h ⟨k, v, t, record⟩ f.outside → Also v t record → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room out (c.Changes v) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  HeapRest.callTellsMay (Also := Also) good det site hit entry aim same place clear d within (fun v came owed due changes => (assume v came owed due changes).imp_left Behaves.answers) owes rest

/-- As `HeapRest.call`, and also hands the caller `StaysFor` from `origin` to `t` for every byte
outside `own.bytes h` and `own.Taken` (or in `errno`), so live blocks keep `Usable` across calls. -/
theorem HeapRest.callStays {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v ∧
      own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q →
        own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, PathCall.Entry E target pc origin out v → c.Gives v t →
      own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room out (c.Changes v) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  HeapRest.callTells (Also := fun _ _ _ => True) good det site hit entry aim same place clear d within
    (fun v came owed due changes => (assume v came owed due changes).imp_right fun go t record ret => ⟨go t record ret, trivial⟩)
    owes (fun v t record w ent gives goes _ => rest v t record w ent gives goes)

/-! ## Filled-in rules for `strlen`, `memcpy`, `malloc`, `calloc`, `realloc`, and `free` -/

private theorem AfterHeap.weaken {changes₁ changes₂ : BitVec 64 → Prop}
    (a : AfterHeap room out changes₁ w) (sub : ∀ q, changes₁ q → changes₂ q) :
    AfterHeap room out changes₂ w :=
  ⟨a.sp, a.saved, fun q low has no far => a.same q low has (fun c => no (sub q c)) far⟩

/-- `strlen(x0)` in a function with an allocator: returns `xs.length` in `x0`, leaves heap
ownership unchanged, and changes only `own.bytes h` and the callee's stack. -/
theorem HeapRest.strlen {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {p : BitVec 64} {xs : List (BitVec 8)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (quiet : f.outside = .quiet) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Library.C.strlen (own.bytes h)) own h .quiet v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = p) (nz : NoZero xs)
    (src : Library.C.Source (own.bytes h) origin room out p (xs ++ [0#8]))
    (rest : ∀ v t record w, w.g[0] = BitVec.ofNat 64 xs.length →
      own.Same h (⟨k, v, t, record⟩ :: h) →
      AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 0 (by decide) (by decide)).trans arg0
  have one := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (show Library.C.Lent (own.bytes h) room v v.regs.gpr[0] (xs ++ [0#8]) by rw [a0 ent]; exact src.lent ent)
  refine HeapRest.callStays good det site hit entry aim same place clear d within assume ?_ ?_
  · intro v ent
    refine ⟨(is v).owes room E ⟨xs, nz, one ent⟩ trivial, by rw [quiet]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent gives go regs _ after stays
    have g : t.regs.gpr[0] = BitVec.ofNat 64 xs.length :=
      ((is v).gives t gives) xs nz (one ent).area.none
    rw [quiet] at go stays
    have after' : AfterHeap room out (own.bytes h) w :=
      after.weaken fun q ch => ((is v).changes q ch).elim id False.elim
    have stays' : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun no => ⟨no, id⟩
    exact rest v t record w (by rw [regs]; exact g) go after' stays'

/-- `memcpy(x0, x1, x2)` in a function with an allocator: owes that the destination bytes lie in
`scope h`, copies `xs` into `dst`, leaves heap ownership unchanged, and keeps access outside `own.bytes h`. -/
theorem HeapRest.memcpy {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {dst src : BitVec 64} {xs : List (BitVec 8)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (quiet : f.outside = .quiet) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Library.C.memcpy (own.bytes h)) own h .quiet v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = dst) (arg1 : out.g[1] = src) (count : out.g[2].toNat = xs.length)
    (source : Library.C.Source (own.bytes h) origin room out src xs)
    (dest : Library.C.Dest (own.bytes h) E origin room out dst xs.length)
    (apart : ∀ i < xs.length, ∀ j < xs.length, dst + BitVec.ofNat 64 i ≠ src + BitVec.ofNat 64 j)
    (inScope : ∀ q, InFootX dst xs.length q → scope h q)
    (rest : ∀ v t record w, w.g[0] = dst →
      (∀ i (hi : i < xs.length), w.V (dst + BitVec.ofNat 64 i) = some xs[i]) →
      w.V = memory t →
      own.Same h (⟨k, v, t, record⟩ :: h) →
      AfterHeap room out (Library.C.Writes (own.bytes h) dst xs.length) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 0 (by decide) (by decide)).trans arg0
  have a1 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 1 (by decide) (by decide)).trans arg1
  have a2 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (congrArg BitVec.toNat (ent.regs.regs 2 (by decide) (by decide))).trans count
  refine HeapRest.callStays good det site hit entry aim same place clear d within assume ?_ ?_
  · intro v ent
    have len : v.regs.gpr[2].toNat = xs.length := a2 ent
    have hsrc : Library.C.Lent (own.bytes h) room v v.regs.gpr[1] xs := by rw [a1 ent]; exact source.lent ent
    have hdst : Library.C.Target (own.bytes h) room E v v.regs.gpr[0] v.regs.gpr[2].toNat := by rw [a0 ent, len]; exact dest.targetOf ent
    have far : ∀ i < v.regs.gpr[2].toNat, ∀ j < v.regs.gpr[2].toNat,
        v.regs.gpr[0] + BitVec.ofNat 64 i ≠ v.regs.gpr[1] + BitVec.ofNat 64 j := by
      rw [a0 ent, a1 ent, len]; exact apart
    refine ⟨(is v).owes room E ⟨⟨⟨xs, len.symm, hsrc⟩, hdst⟩, far⟩ trivial,
      by rw [quiet]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with (inDst | lib) | taken
    · rw [a0 ent, len] at inDst
      exact .inr (.inr (inScope q inDst))
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent gives go regs mem after stays
    have g := (is v).gives t gives
    have g0 : t.regs.gpr[0] = dst := g.1.trans (a0 ent)
    have gCopy : ∀ i < xs.length, memory t (dst + BitVec.ofNat 64 i) = memory v (src + BitVec.ofNat 64 i) := by
      intro i hi
      have h := g.2 i (by rw [a2 ent]; exact hi)
      rwa [a0 ent, a1 ent] at h
    rw [quiet] at go stays
    have after' : AfterHeap room out (Library.C.Writes (own.bytes h) dst xs.length) w :=
      after.weaken fun q ch => by
        rcases (is v).changes q ch with (inDst | lib) | taken
        · rw [a0 ent, a2 ent] at inDst; exact .inl inDst
        · exact .inr lib
        · exact False.elim taken
    have stays' : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun no => ⟨no, id⟩
    refine rest v t record w (by rw [regs]; exact g0) (fun i hi => ?_) mem go after' stays'
    rw [mem, gCopy i hi]
    exact (source.source.area ent).byte hi

/-- `malloc(x0)`: splits into NULL (heap unchanged) and a new `Usable` block of physical size `m ≥ sz`. -/
theorem HeapRest.malloc {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {sz : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.gives (.reg 0))) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h .malloc) own h (.system (.gives (.reg 0))) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = sz)
    (onNull : ∀ v t record w, arg 64 v 0 = sz → w.g[0] = 0#64 → arg 64 t 0 = 0#64 →
      own.Same h (⟨k, v, t, record⟩ :: h) →
      AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t record w m, arg 64 v 0 = sz → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, record⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) sz.toNat m →
      AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 0 (by decide) (by decide)).trans arg0
  refine HeapRest.callStays good det site hit entry aim same place clear d within assume ?_ ?_
  · intro v _
    refine ⟨(is v).owes room E trivial trivial, by rw [kind]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent _ go regs _ after stays
    have av : arg 64 v 0 = sz := a0 ent
    rw [kind] at go stays
    have after' : AfterHeap room out (own.bytes h) w :=
      after.weaken fun q ch => ((is v).changes q ch).elim id False.elim
    have stays' : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun no => ⟨no, id⟩
    rcases go with ⟨zero, sameH⟩ | ⟨m, fresh⟩
    · exact onNull v t record w av (by rw [regs]; exact zero) zero sameH after' stays'
    · rw [Size.of, av] at fresh
      exact onNew v t record w m av (by rw [regs]; rfl) fresh after' stays'

/-- `calloc(x0, x1)`: splits into NULL and a new `Usable` block whose `cnt * sz` requested bytes are zero. -/
theorem HeapRest.calloc {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {cnt sz : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.gives (.times 0 1))) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h .calloc) own h (.system (.gives (.times 0 1))) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = cnt) (arg1 : out.g[1] = sz)
    (onNull : ∀ v t record w, arg 64 v 0 = cnt → arg 64 v 1 = sz →
      w.g[0] = 0#64 → arg 64 t 0 = 0#64 → own.Same h (⟨k, v, t, record⟩ :: h) →
      AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t record w m, arg 64 v 0 = cnt → arg 64 v 1 = sz → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, record⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) (cnt.toNat * sz.toNat) m →
      (∀ i < cnt.toNat * sz.toNat, w.V (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8) →
      AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 0 (by decide) (by decide)).trans arg0
  have a1 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 1 (by decide) (by decide)).trans arg1
  refine HeapRest.callStays good det site hit entry aim same place clear d within assume ?_ ?_
  · intro v _
    refine ⟨(is v).owes room E trivial trivial, by rw [kind]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent gives go regs mem after stays
    have av0 : arg 64 v 0 = cnt := a0 ent
    have av1 : arg 64 v 1 = sz := a1 ent
    have zbytes := (is v).gives t gives
    rw [kind] at go stays
    have after' : AfterHeap room out (own.bytes h) w :=
      after.weaken fun q ch => ((is v).changes q ch).elim id False.elim
    have stays' : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun no => ⟨no, id⟩
    rcases go with ⟨zero, sameH⟩ | ⟨m, fresh⟩
    · exact onNull v t record w av0 av1 (by rw [regs]; exact zero) zero sameH after' stays'
    · rw [Size.of, av0, av1] at fresh
      have zeros : ∀ i < cnt.toNat * sz.toNat, w.V (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8 := by
        rcases zbytes with zero | allZ
        · exact absurd zero fresh.some
        · intro i hi
          rw [mem]
          exact allZ i (by simp [Size.of, av0, av1]; exact hi)
      exact onNew v t record w m av0 av1 (by rw [regs]; rfl) fresh zeros after' stays'

/-- `realloc` and `reallocarray`, `z` says how many bytes, `n` is that number at this call. The two splits are those of `HeapRest.realloc`. -/
theorem HeapRest.moves {z : Size} {n : Nat} {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {p : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.moves 0 z)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c ⟨fun _ _ _ => True, fun _ => own.bytes h, fun _ _ => True⟩ own h (.system (.moves 0 z)) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = p) (amount : ∀ v, PathCall.Entry E target pc origin out v → z.of v = n)
    (nz : n ≠ 0) (due : p = 0#64 ∨ own.Ours h p)
    (onNull : ∀ v t record w, PathCall.Entry E target pc origin out v → arg 64 v 0 = p →
      w.g[0] = 0#64 → arg 64 t 0 = 0#64 → own.Same h (⟨k, v, t, record⟩ :: h) →
      StaysFor (own.Block h p) v t →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      (∀ q, own.Block h p q → (memory v q).isSome = true → memory t q = memory v q) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t record w m, PathCall.Entry E target pc origin out v → arg 64 v 0 = p → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, record⟩ :: h) (fun q => own.bytes h q ∨ own.Block h p q)
        (fun r j => own.given h r j ∧ r ≠ p) t (arg 64 t 0) n m →
      (∀ j, own.given h p j → ∀ i < min j n, (memory v (p + BitVec.ofNat 64 i)).isSome = true →
        w.V (arg 64 t 0 + BitVec.ofNat 64 i) = memory v (p + BitVec.ofNat 64 i)) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 0 (by decide) (by decide)).trans arg0
  refine HeapRest.callStays good det site hit entry aim same place clear d within assume ?_ ?_
  · intro v ent
    have av0 : arg 64 v 0 = p := a0 ent
    have owesB : own.OwesBlock h v (.system (.moves 0 z)) := by
      refine ⟨?_, ?_⟩
      · rwa [amount v ent]
      · rwa [av0]
    refine ⟨(is v).owes room E trivial owesB, by rw [kind]; exact owesB, ?_⟩
    intro q ch
    rw [kind]
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact .inr (.inl taken)
  · intro v t record w ent _ go regs mem after stays
    have av0 : arg 64 v 0 = p := a0 ent
    rw [kind] at go stays
    have takenIff : ∀ q, own.Taken h v (.system (.moves 0 z)) q ↔ p ≠ 0#64 ∧ own.Block h p q := by
      intro q; change arg 64 v 0 ≠ 0#64 ∧ own.Block h (arg 64 v 0) q ↔ _; rw [av0]
    have after' : AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w :=
      after.weaken fun q ch => by
        rcases (is v).changes q ch with lib | taken
        · exact .inl lib
        · exact .inr ((takenIff q).mp taken)
    have stays' : StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun ⟨h1, h2⟩ => ⟨h1, fun ht => h2 ((takenIff q).mp ht)⟩
    rcases go with ⟨zero, sameH, stayOld, copyOld⟩ | ⟨⟨m, fresh⟩, copied⟩
    · have whole_ := (StaysFor.ofWalks ent.snap.1).trans stayOld
      have stayOld := d.block_stays stayOld (p := p)
      rw [av0] at copyOld
      exact onNull v t record w ent av0 (by rw [regs]; exact zero) zero sameH stayOld whole_ copyOld after' stays'
    · rw [amount v ent, av0] at fresh copied
      exact onNew v t record w m ent av0 (by rw [regs]; rfl) fresh (fun j g i hi there => by rw [mem]; exact copied j g i hi there) after' stays'

/-- `realloc(x0, x1)`: requires `sz ≠ 0` and `p = 0 ∨ own.Ours h p`; splits into NULL (old block
kept with `StaysFor` and unchanged contents) and a new `Usable` block with copied prefix. -/
theorem HeapRest.realloc {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {p sz : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.moves 0 (.reg 1))) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h .realloc) own h (.system (.moves 0 (.reg 1))) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = p) (arg1 : out.g[1] = sz)
    (nz : sz.toNat ≠ 0) (due : p = 0#64 ∨ own.Ours h p)
    (onNull : ∀ v t record w, arg 64 v 0 = p → arg 64 v 1 = sz →
      w.g[0] = 0#64 → arg 64 t 0 = 0#64 → own.Same h (⟨k, v, t, record⟩ :: h) →
      StaysFor (own.Block h p) v t →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      (∀ q, own.Block h p q → (memory v q).isSome = true → memory t q = memory v q) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t record w m, arg 64 v 0 = p → arg 64 v 1 = sz → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, record⟩ :: h) (fun q => own.bytes h q ∨ own.Block h p q)
        (fun r j => own.given h r j ∧ r ≠ p) t (arg 64 t 0) sz.toNat m →
      (∀ j, own.given h p j → ∀ i < min j sz.toNat, (memory v (p + BitVec.ofNat 64 i)).isSome = true →
        w.V (arg 64 t 0 + BitVec.ofNat 64 i) = memory v (p + BitVec.ofNat 64 i)) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a1 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 1 (by decide) (by decide)).trans arg1
  exact HeapRest.moves good det site hit entry aim same kind place clear d within is assume arg0
    (fun v ent => by show (arg 64 v 1).toNat = _; rw [show arg 64 v 1 = sz from a1 ent]) nz due
    (fun v t record w ent a0 => onNull v t record w a0 (a1 ent)) (fun v t record w m ent a0 => onNew v t record w m a0 (a1 ent))

/-- `reallocarray(x0, x1, x2)`: as `realloc`, with x1 times x2 bytes. The product is a natural number, so nothing is lost in it. -/
theorem HeapRest.reallocarray {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {p cnt sz : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.moves 0 (.times 1 2))) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h .reallocarray) own h (.system (.moves 0 (.times 1 2))) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = p) (arg1 : out.g[1] = cnt) (arg2 : out.g[2] = sz)
    (nz : cnt.toNat * sz.toNat ≠ 0) (due : p = 0#64 ∨ own.Ours h p)
    (onNull : ∀ v t record w, arg 64 v 0 = p → arg 64 v 1 = cnt → arg 64 v 2 = sz →
      w.g[0] = 0#64 → arg 64 t 0 = 0#64 → own.Same h (⟨k, v, t, record⟩ :: h) →
      StaysFor (own.Block h p) v t →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      (∀ q, own.Block h p q → (memory v q).isSome = true → memory t q = memory v q) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t record w m, arg 64 v 0 = p → arg 64 v 1 = cnt → arg 64 v 2 = sz → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, record⟩ :: h) (fun q => own.bytes h q ∨ own.Block h p q)
        (fun r j => own.given h r j ∧ r ≠ p) t (arg 64 t 0) (cnt.toNat * sz.toNat) m →
      (∀ j, own.given h p j → ∀ i < min j (cnt.toNat * sz.toNat), (memory v (p + BitVec.ofNat 64 i)).isSome = true →
        w.V (arg 64 t 0 + BitVec.ofNat 64 i) = memory v (p + BitVec.ofNat 64 i)) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a1 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 1 (by decide) (by decide)).trans arg1
  have a2 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 2 (by decide) (by decide)).trans arg2
  exact HeapRest.moves good det site hit entry aim same kind place clear d within is assume arg0
    (fun v ent => by show (arg 64 v 1).toNat * (arg 64 v 2).toNat = _; rw [show arg 64 v 1 = cnt from a1 ent, show arg 64 v 2 = sz from a2 ent]) nz due
    (fun v t record w ent a0 => onNull v t record w a0 (a1 ent) (a2 ent)) (fun v t record w m ent a0 => onNew v t record w m a0 (a1 ent) (a2 ent))

/-- A product that doesn't fit into 64 bits, or that is larger than any block: then NULL is the only answer that the claim allows. So nobody need describe what `reallocarray` does with a product that is too large. -/
theorem reallocarray_too_large {c : Call} (go : own.GoesOn h c (.system (Known.blocks .reallocarray)))
    (large : 2^55 < (arg 64 c.first 1).toNat * (arg 64 c.first 2).toNat) : arg 64 c.back 0 = 0#64 := by
  rcases go with ⟨zero, _⟩ | ⟨⟨m, fresh⟩, _⟩
  · exact zero
  · have size := fresh.size
    change (arg 64 c.first 1).toNat * (arg 64 c.first 2).toNat ≤ m ∧ _ at size
    omega

/-- `free(x0)`: requires `p = 0 ∨ own.Ours h p`, reclaims the block (if non-null), and changes
only `own.bytes h`, the freed block, and the callee's stack. -/
theorem HeapRest.free {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {p : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.takes 0)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h .free) own h (.system (.takes 0)) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = p) (due : p = 0#64 ∨ own.Ours h p)
    (rest : ∀ v t record w, arg 64 v 0 = p →
      own.GoesOn h ⟨k, v, t, record⟩ (.system (.takes 0)) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 0 (by decide) (by decide)).trans arg0
  refine HeapRest.callStays good det site hit entry aim same place clear d within assume ?_ ?_
  · intro v ent
    have av0 : arg 64 v 0 = p := a0 ent
    have owesB : own.OwesBlock h v (.system (.takes 0)) := by
      show arg 64 v 0 = 0 ∨ own.Ours h (arg 64 v 0)
      rwa [av0]
    refine ⟨(is v).owes room E trivial owesB, by rw [kind]; exact owesB, ?_⟩
    intro q ch
    rw [kind]
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact .inr (.inl taken)
  · intro v t record w ent _ go _ _ after stays
    have av0 : arg 64 v 0 = p := a0 ent
    rw [kind] at go stays
    have takenIff : ∀ q, own.Taken h v (.system (.takes 0)) q ↔ p ≠ 0#64 ∧ own.Block h p q := by
      intro q; change arg 64 v 0 ≠ 0#64 ∧ own.Block h (arg 64 v 0) q ↔ _; rw [av0]
    have after' : AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w :=
      after.weaken fun q ch => by
        rcases (is v).changes q ch with lib | taken
        · exact .inl lib
        · exact .inr ((takenIff q).mp taken)
    have stays' : StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun ⟨h1, h2⟩ => ⟨h1, fun ht => h2 ((takenIff q).mp ht)⟩
    exact rest v t record w av0 go after' stays'

/-! ## Calls through function pointers -/

/-- `HeapRest.blrStays`, also for a function that may end the program (`mayEnd`): then only what holds at each return is asked of the assumption. After each return all goes on as there. -/
theorem HeapRest.blrStaysMay {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room out)
    (there : ∃ i, E.code target i)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target)
    (same : f.own = own) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v →
      Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Answers f.mayEnd f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, Through.Came E target pc origin out v → c.Owes room E v ∧
      own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q →
        own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, Through.Came E target pc origin out v → Returns f.outside E v t record own h → c.Gives v t →
      own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room out (c.Changes v) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, calls, walk, regs, height, mem⟩ :=
    Through.stepBlr good det site.code there site.hrn site.reg here snap
  have ev : Through.Came E target pc origin out v := ⟨calls.there, walk, regs, height, mem⟩
  have link := ev.link
  have go : Goes E f.entry false f.target u v := by rw [entry, aim]; exact calls
  have stays := prev.stays.trans (.ofWalks walk)
  obtain ⟨due, block, changes⟩ := owes v ev
  obtain ⟨behaves, update⟩ := assume v ⟨u, prev.passed, here, calls, stays⟩
    ⟨calls.there, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume,
     by rw [height]; exact stays.budget site.stack fun q b => .inl (clear q b),
     by rw [height]; exact site.level⟩ due changes
  have atPlace : u.regs._PC ∈ f.places .call := by rw [here.1]; exact place
  refine Sure.into (how := .call) hit (by decide) atPlace go (fun no => by rw [entry] at no; cases no)
    (height ▸ site.below) (by rw [same]; exact behaves.some) ?_
  intro t record ret
  have passed := prev.passed.back (how := .call) hit (by decide) atPlace go ret
  rw [same] at ret
  obtain ⟨ready, back⟩ := kept_system (behaves.each t record ret)
  have continue_ : StaysFor own.leaves s t := stays.trans (back.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun b => no (within _ b), fun b => no (block.taken_whole d b)⟩
    · exact .inr err))
  have stepStays := (StaysFor.ofWalks walk).trans back.stays
  let w : StateSnap := ⟨t.regs.gpr, out.sp, none, memory t⟩
  refine rest v t record w ev ret back.gives (update t record ret) rfl rfl ⟨rfl, ?_, ?_⟩ stepStays t
    ⟨passed, low_trans (low_trans prev.floats (low_run calls.step)) back.float, continue_⟩
    (link ▸ ready) ⟨.refl _, rfl, back.sp.trans height, trivial, fun _ _ => rfl⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    exact ev.reg j hj ne
  · intro q low has no far
    have atV : memory v q = out.V q := mem q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far

theorem HeapRest.blrStays {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room out)
    (there : ∃ i, E.code target i)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target)
    (same : f.own = own) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v →
      Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, Through.Came E target pc origin out v → c.Owes room E v ∧
      own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q →
        own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, Through.Came E target pc origin out v → Returns f.outside E v t record own h → c.Gives v t →
      own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room out (c.Changes v) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  HeapRest.blrStaysMay good det site there hit entry aim same place clear d within (fun v came owed due changes => (assume v came owed due changes).imp_left Behaves.answers) owes rest

theorem HeapRest.allocator {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {z : Size} {al : Align} {zeros : Bool} {sz : Nat}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room out)
    (there : ∃ i, E.code target i)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.gives z al)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h (.allocator (.gives z al) zeros)) own h (.system (.gives z al)) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v →
      Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (size : ∀ v, Through.Came E target pc origin out v → z.of v = sz ∧ z.fits v) (nz : sz ≠ 0)
    (onNull : ∀ v t w, Through.Came E target pc origin out v → w.g[0] = 0#64 → arg 64 t 0 = 0#64 →
      own.Same h (⟨k, v, t, .none⟩ :: h) →
      AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t w m, Through.Came E target pc origin out v → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, .none⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) sz m al →
      (zeros = true → ∀ i < sz, w.V (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8) →
      w.V = memory t →
      AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  refine HeapRest.blrStays good det site there hit entry aim same place clear d within assume ?_ ?_
  · intro v ent
    refine ⟨(is v).owes room E ⟨fun e => nz ((size v ent).1.symm.trans e), (size v ent).2⟩ trivial, by rw [kind]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent ret gives go regs mem after stays
    rw [kind] at ret go stays
    obtain rfl : record = Dealt.none := ret.2.2
    have after' : AfterHeap room out (own.bytes h) w :=
      after.weaken fun q ch => ((is v).changes q ch).elim id False.elim
    have stays' : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun no => ⟨no, id⟩
    rcases go with ⟨zero, sameH⟩ | ⟨m, fresh⟩
    · exact onNull v t w ent (by rw [regs]; exact zero) zero sameH after' stays'
    · have av := (size v ent).1
      rw [av] at fresh
      exact onNew v t w m ent (by rw [regs]; rfl) fresh (fun yes => by
        have zero := ((is v).gives t gives yes).resolve_left fresh.some
        rw [mem, ← av]
        exact zero) mem after' stays'

theorem HeapRest.allocatorMove {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {p : BitVec 64} {r sz : Nat} {z : Size} {al : Align}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room out)
    (there : ∃ i, E.code target i)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.moves r z al)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h (.allocator (.moves r z al) false)) own h (.system (.moves r z al)) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v →
      Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (pointer : ∀ v, Through.Came E target pc origin out v → arg 64 v r = p)
    (size : ∀ v, Through.Came E target pc origin out v → z.of v = sz ∧ z.fits v)
    (nz : sz ≠ 0) (due : p = 0#64 ∨ own.Ours h p)
    (onNull : ∀ v t w, arg 64 v r = p → z.of v = sz →
      w.g[0] = 0#64 → arg 64 t 0 = 0#64 → own.Same h (⟨k, v, t, .none⟩ :: h) →
      StaysFor (own.Block h p) v t →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      (∀ q, own.Block h p q → (memory v q).isSome = true → memory t q = memory v q) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t w m, arg 64 v r = p → z.of v = sz → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, .none⟩ :: h) (fun q => own.bytes h q ∨ own.Block h p q)
        (fun r j => own.given h r j ∧ r ≠ p) t (arg 64 t 0) sz m al →
      (∀ j, own.given h p j → ∀ i < min j sz, (memory v (p + BitVec.ofNat 64 i)).isSome = true →
        w.V (arg 64 t 0 + BitVec.ofNat 64 i) = memory v (p + BitVec.ofNat 64 i)) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  refine HeapRest.blrStays good det site there hit entry aim same place clear d within assume ?_ ?_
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
  · intro v t record w ent ret _ go regs mem after stays
    have av0 : arg 64 v r = p := pointer v ent
    have av1 : z.of v = sz := (size v ent).1
    rw [kind] at ret go stays
    obtain rfl : record = Dealt.none := ret.2.2
    have takenIff : ∀ q, own.Taken h v (.system (.moves r z al)) q ↔ p ≠ 0#64 ∧ own.Block h p q := by
      intro q; change arg 64 v r ≠ 0#64 ∧ own.Block h (arg 64 v r) q ↔ _; rw [av0]
    have after' : AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w :=
      after.weaken fun q ch => by
        rcases (is v).changes q ch with lib | taken
        · exact .inl lib
        · exact .inr ((takenIff q).mp taken)
    have stays' : StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun ⟨h1, h2⟩ => ⟨h1, fun ht => h2 ((takenIff q).mp ht)⟩
    rcases go with ⟨zero, sameH, stayOld, copyOld⟩ | ⟨⟨m, fresh⟩, copied⟩
    · have whole_ := (StaysFor.ofWalks ent.walk).trans stayOld
      have stayOld := d.block_stays stayOld (p := p)
      rw [av0] at copyOld
      exact onNull v t w av0 av1 (by rw [regs]; exact zero) zero sameH stayOld whole_ copyOld after' stays'
    · rw [av0, av1] at fresh copied
      exact onNew v t w m av0 av1 (by rw [regs]; rfl) fresh (fun j g i hi there => by rw [mem]; exact copied j g i hi there) after' stays'

theorem HeapRest.takes {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
    {p : BitVec 64} {r : Nat}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room out)
    (there : ∃ i, E.code target i)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.takes r)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (dueCall : ∀ v, Through.Came E target pc origin out v → c.Owes room E v)
    (changes : ∀ v q, c.Changes v q → own.bytes h q ∨ own.Taken h v (.system (.takes r)) q)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v →
      Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (pointer : ∀ v, Through.Came E target pc origin out v → arg 64 v r = p) (due : p = 0#64 ∨ own.Ours h p)
    (rest : ∀ v t w, Through.Came E target pc origin out v → w.V = memory t →
      own.GoesOn h ⟨k, v, t, .none⟩ (.system (.takes r)) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  refine HeapRest.blrStays good det site there hit entry aim same place clear d within assume ?_ ?_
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
  · intro v t record w ent ret _ go _ mem after stays
    have av0 : arg 64 v r = p := pointer v ent
    rw [kind] at ret go stays
    obtain rfl : record = Dealt.none := ret.2.2
    have takenIff : ∀ q, own.Taken h v (.system (.takes r)) q ↔ p ≠ 0#64 ∧ own.Block h p q := by
      intro q; change arg 64 v r ≠ 0#64 ∧ own.Block h (arg 64 v r) q ↔ _; rw [av0]
    have after' : AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w :=
      after.weaken fun q ch => by
        rcases changes v q ch with lib | taken
        · exact .inl lib
        · exact .inr ((takenIff q).mp taken)
    have stays' : StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun ⟨h1, h2⟩ => ⟨h1, fun ht => h2 ((takenIff q).mp ht)⟩
    exact rest v t w ent mem go after' stays'

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
