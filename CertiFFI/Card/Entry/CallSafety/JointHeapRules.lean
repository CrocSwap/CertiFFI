/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeap
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.CompareValue
noncomputable section
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Behind)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Release.Export.KitMem (Untagged)
variable {s t u v d origin : State} {E : Env} {plan : AccessPlan} {own : Own}
  {scope : History → BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop}
  {h : History} {out w : StateSnap} {pc target q : BitVec 64} {n room F : Nat}

/-! Rules for a proof with calls that change the heap. `HeapRest` is `Rest` with a second base state: `s` is the entry, `origin` the state behind the last call, and `out` speaks of memory from `origin` on.
ONLY direct calls (`bl`) of functions at a fixed distance, without signed return addresses. Calls through a pointer and last jumps are not covered here. -/

theorem StaysFor.trans {P : BitVec 64 → Prop} (a : StaysFor P s t) (b : StaysFor P t u) :
    StaysFor P s u :=
  ⟨fun _ l x => b.normal _ l (a.normal _ l x),
   fun _ _ l x => b.write _ _ l (a.write _ _ l x)⟩

theorem StaysFor.weaken {P Q : BitVec 64 → Prop} (a : StaysFor P s t)
    (sub : ∀ q, Q q → P q) : StaysFor Q s t :=
  ⟨fun q l => a.normal q (sub q l), fun _ _ l => a.write _ _ fun i hi => sub _ (l i hi)⟩

/-- The old block after NULL from `realloc`, by itself: a block that is given out lies outside the library's bytes. -/
theorem Own.Tidy.block_stays {own : Own} {h : History} (tidy : own.Tidy h) {p : BitVec 64}
    (a : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) s t) : StaysFor (own.Block h p) s t :=
  a.weaken fun q ⟨m, given, inside⟩ => .inl (tidy.out p m given q inside)
/-- A block that a helper might have taken and did not, by itself: it lies outside the library's bytes and outside every block that is gone. -/
theorem Own.Tidy.left_stays {own : Own} {h : History} (tidy : own.Tidy h) {p : BitVec 64} {gone : List (BitVec 64)} (still : p ∉ gone)
    (a : StaysFor (fun q => (¬ own.bytes h q ∧ ¬ ∃ p ∈ gone, own.Block h p q) ∨ Claim.bytes own.errno 4 q) s t) : StaysFor (own.Block h p) s t :=
  a.weaken fun q ⟨m, given, inside⟩ => .inl ⟨tidy.out p m given q inside, fun ⟨p', mem, k, given', inside'⟩ =>
    tidy.apart p m p' k given given' (fun e => still (e ▸ mem)) q inside inside'⟩

theorem StaysFor.budget {P : BitVec 64 → Prop} {p : BitVec 64}
    (a : StaysFor P s t) (b : ByteBudget E s p n) (each : ∀ q, InFootX p n q → P q) :
    ByteBudget E t p n := by
  refine ⟨⟨b.alignBot, b.alignBits, fun j hj => a.normal _ (each _ ⟨j, hj, rfl⟩) (b.normal j hj),
    fun k hk => a.write _ _ ?_ (b.w16 k hk), b.low, b.inW⟩, fun j hj => a.write _ _ ?_ (b.byte j hj)⟩
  · intro i hi
    exact each _ ⟨16 * k + i, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · intro i hi
    exact each _ ⟨j + i, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

def NoFar (plan : AccessPlan) (fars : List Far) : Prop :=
  ∀ f ∈ fars, ∀ x, plan f.target ≠ some x

theorem NoFar.passed (apart : NoFar plan fars) (p : Passed fars E s h u)
    {P : BitVec 64 → Prop} (r : Recorded plan E P n u t) : Passed fars E s h t := by
  refine p.on (n := n) ?_
  intro main k
  obtain ⟨xs, ks, os, path, len, each⟩ := r.visits main k
  refine ⟨xs, ks, os, path, len, ?_⟩
  intro st mem forbidden
  obtain ⟨ok, _, op, al, row, _⟩ := each st mem
  rcases forbidden with home | ⟨_, f, mf, e⟩
  · exact ok.1 home.1
  · exact apart f mf (op, al) (e ▸ row)

structure BeforeHeap (fars : List Far) (own : Own) (E : Env) (s origin : State)
    (h : History) (u : State) : Prop where
  passed : Passed fars E s h u
  floats : Library.LowFloats s u
  stays : StaysFor own.leaves s origin

def HeapRest (plan : AccessPlan) (E : Env) (scope : History → BitVec 64 → Prop)
    (fars : List Far) (own : Own) (Done : History → State → Prop)
    (s origin : State) (h : History) (pc : BitVec 64) (out : StateSnap) : Prop :=
  ∀ u, BeforeHeap fars own E s origin h u → At E pc u → atSnap origin out u →
    Sure false plan (fun _ => E) scope fars [] s.regs.SP_EL0 Done h u

theorem HeapRest.start (here : At E pc s) (snap : atSnap s out s)
    (rest : HeapRest plan E scope fars own Done s s [] pc out) :
    Sure false plan (fun _ => E) scope fars [] s.regs.SP_EL0 Done [] s :=
  rest s ⟨.start, fun _ _ _ => rfl, .ofWalks (.refl _)⟩ here snap

theorem HeapRest.path {next : BitVec 64} (apart : NoFar plan fars)
    (path : RecordedContractN plan E (scope h) n pc next (atSnap origin out) (atSnap origin w))
    (rest : HeapRest plan E scope fars own Done s origin h next w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, moved, there, snap', log⟩ := path u here snap
  exact .own (n := n) (t := v) ⟨moved, .inl log⟩ (rest v
    ⟨apart.passed prev.passed log, low_trans prev.floats (low_run moved), prev.stays⟩ there snap')

theorem HeapRest.finish (good : E.Safe) (det : CodeDet E.code) (ret : Return.RetRow plan E pc)
    (low : E.ret.toNat < 2^55) (lr : out.g[30] = E.ret)
    (post : ∀ t, t.regs._PC = E.ret → Library.LowFloats s t → StaysFor own.leaves s origin →
      atSnap origin out t → Done h t) : HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨_, placed⟩ := ret.placed
  obtain ⟨t, moved, stop, snap', log⟩ := Recorded.stepReturn (P := scope h) good det ret.code
    (by rwa [lr]) lr here snap placed
  exact .own (t := t) ⟨moved, .inl log⟩ (.done (post t stop
    (low_trans prev.floats (low_run moved)) prev.stays snap'))

structure AfterHeap (room : Nat) (out : StateSnap) (changes : BitVec 64 → Prop) (w : StateSnap) : Prop where
  sp : w.sp = out.sp
  saved : ∀ j (hj : j < 31), 19 ≤ j → j ≠ 30 → w.g[j] = out.g[j]
  same : ∀ q, Untagged q → (out.V q).isSome = true → ¬ changes q → ¬ Library.Lent room out q → w.V q = out.V q

theorem kept_system {o : Outside} {c : Library.Contract}
    (back : Kept o false .call c E room v d own h) :
    At E v.regs.gpr[30] d ∧ BackSystem c E room v d own h o := by
  cases o with
  | system => exact ⟨back.1, back.2.1⟩
  | quiet =>
    have b : Library.Back c E room v d := back.1
    exact ⟨b.ready, .ofWalks b.walk, b.sp, b.saved, b.float, fun q l _ => b.same q l, b.gives⟩

theorem Own.OwesBlock.taken_whole {o : Outside} (due : own.OwesBlock h v o) (tidy : own.Tidy h)
    (hit : own.Taken h v o q) : own.whole q := by
  cases o with
  | quiet => cases hit
  | system b =>
    cases b with
    | none | gives => cases hit
    | takes => exact tidy.block_whole due hit.2
    | moves => exact tidy.block_whole due.2 hit.2
    | told => obtain ⟨x,mx,_,b⟩ := hit; exact tidy.block_whole (due.1 x mx) b

/-- `HeapRest.call`, with one more fact `Also` about the return that an assumption gives: for a function that lends memory what `HoldsLent` says of it. -/
theorem HeapRest.call_also {k distance : Nat} {Also : State → State → Dealt → Prop} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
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
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k,v,t,record⟩ f.outside ∧ Also v t record)
    (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v ∧
      own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q →
        own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, PathCall.Entry E target pc origin out v → c.Gives v t →
      own.GoesOn h ⟨k,v,t,record⟩ f.outside → Also v t record → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room out (c.Changes v) w →
      HeapRest plan E scope fars own Done s t (⟨k,v,t,record⟩ :: h) (pc + 4#64) w) :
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
  refine .far (how := .call) hit (by decide) atPlace go (fun _ => ent.log)
    (height ▸ site.below) (by rw [same]; exact behaves.1) ?_
  intro t record ret
  have passed := prev.passed.back (how := .call) hit (by decide) atPlace go ret
  rw [same] at ret
  obtain ⟨ready, back⟩ := kept_system (behaves.2 t record ret)
  have continue_ : StaysFor own.leaves s t := stays.trans (back.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun b => no (within _ b), fun b => no (block.taken_whole d b)⟩
    · exact .inr err))
  let w : StateSnap := ⟨t.regs.gpr, out.sp, none, memory t⟩
  refine rest v t record w ev back.gives (update t record ret).1 (update t record ret).2 rfl rfl ⟨rfl, ?_, ?_⟩ t
    ⟨passed, low_trans (low_trans prev.floats (low_run ent.run)) back.float, continue_⟩
    (link ▸ ready) ⟨.refl _, rfl, back.sp.trans height, trivial, fun _ _ => rfl⟩
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    rw [ent.snap.2.1]
    exact Return.link_arg pc out ⟨j,hj⟩ ne
  · intro q low has no far
    have atV : memory v q = out.V q := ent.snap.2.2.2.2 q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far

theorem HeapRest.call {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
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
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k,v,t,record⟩ f.outside)
    (owes : ∀ v, PathCall.Entry E target pc origin out v → c.Owes room E v ∧
      own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q →
        own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, PathCall.Entry E target pc origin out v → c.Gives v t →
      own.GoesOn h ⟨k,v,t,record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t →
      AfterHeap room out (c.Changes v) w →
      HeapRest plan E scope fars own Done s t (⟨k,v,t,record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  HeapRest.call_also (Also := fun _ _ _ => True) good det site hit entry aim same place clear d within
    (fun v came due owe changes => ⟨(assume v came due owe changes).1, fun t record ret => ⟨(assume v came due owe changes).2 t record ret, trivial⟩⟩) owes
    fun v t record w ent gives goes _ => rest v t record w ent gives goes

theorem heap_low {b : BitVec 64} (low : b.toNat + n ≤ 2^55) {i : Nat} (hi : i < n) :
    Untagged (b + BitVec.ofNat 64 i) := by
  show (b + BitVec.ofNat 64 i).toNat < 2^55
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable {changes : BitVec 64 → Prop}
theorem AfterHeap.far (after : AfterHeap room out changes w)
    (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (lib : ∀ q, changes q → own.whole q)
    (prev : ∀ q, Untagged q → (memory s q).isSome = true → ¬ own.whole q →
      ¬ Library.Stack (F + room) s q → out.V q = memory s q)
    (q : BitVec 64) (low : Untagged q) (has : (memory s q).isSome = true)
    (no : ¬ own.whole q) (far : ¬ Library.Stack (F + room) s q) : w.V q = memory s q := by
  have old := prev q low has no far
  exact (after.same q low (by rwa [old]) (fun c => no (lib q c))
    (fun l => far (Library.lent_in sp l))).trans old

theorem AfterHeap.slot {j : Nat} {x : BitVec 64}
    (after : AfterHeap room out changes w)
    (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (grant : ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 F) F)
    (small : F + room ≤ 2^55)
    (clear : ∀ q, changes q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame F s q)
    (fit : j + 8 ≤ F)
    (slot : Saved.Spill out.V (s.regs.SP_EL0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j) 8 x) :
    Saved.Spill w.V (s.regs.SP_EL0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j) 8 x := by
  intro i hi
  have mem : IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame F s
      (s.regs.SP_EL0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j + BitVec.ofNat 64 i) :=
    ⟨j + i, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩
  have low := heap_low grant.low (show j + i < F by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at low
  have present := slot i hi
  refine (after.same _ low (by rw [present]; rfl) (fun c => clear _ c mem) ?_).trans present
  intro lent
  obtain ⟨r, hr, eq⟩ := lent
  rw [sp] at eq
  have combined : s.regs.SP_EL0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j + BitVec.ofNat 64 i =
      s.regs.SP_EL0 - BitVec.ofNat 64 F - BitVec.ofNat 64 room + BitVec.ofNat 64 (room + (j + i)) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc]
  rw [combined] at eq
  have e := congrArg (fun y => (y - (s.regs.SP_EL0 - BitVec.ofNat 64 F - BitVec.ofNat 64 room)).toNat) eq
  have cancel (a b : BitVec 64) : a + b - a = b := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [cancel, BitVec.toNat_ofNat] at e
  omega

theorem HeapRest.grant {p : BitVec 64} (grant : ByteBudget E s p n)
    (clear : ∀ q, InFootX p n q → ¬ own.whole q)
    (rest : ByteBudget E origin p n → HeapRest plan E scope fars own Done s origin h pc out) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  fun u prev => rest (prev.stays.budget grant fun q b => .inl (clear q b)) u prev

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
