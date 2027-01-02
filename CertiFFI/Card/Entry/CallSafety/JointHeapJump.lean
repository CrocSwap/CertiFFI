/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeapRules
import CertiFFI.Card.Entry.CallSafety.JumpStep
/-! More rules for `HeapRest` (JointHeapRules.lean), for a function that ENDS WITH A JUMP through a pointer (`BR Xn`) into an assumed function that may make system calls and may take back a block:
  `HeapRest.ends`   the beginning, in the words of `Ends`
  `HeapRest.known`  an own run whose end depends on the way, above all a call of a PROVED function or a jump into one; `HeapRest.steps` for a `pathK.body`
  `HeapRest.jump`   the last jump. The partner of `Rest.jump`, which is for headers without system calls
  `Rest.ofHeap`     for a header without an allocator: `Rest` up to here, then `HeapRest.jump`
  `NoFar.of`        what these rules ask of the plan, from the premise `OnlyThese` of the claim and `Through.Apart` of the assumption
Only for functions without vector registers and exits. -/
open IsaWitness.Release.Export.KitMem (Untagged)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : History → BitVec 64 → Prop} {fs : List Code} {fars : List Far} {own : Own} {Done : History → State → Prop} {s origin : State} {h : History} {pc : BitVec 64} {out : StateSnap}

/-- No code runs over the end of the address space, so its instructions stand one behind the other. -/
def Low (fs : List Code) : Prop := ∀ f ∈ fs, (Layout.pc f.pc f.text 0).toNat + 4 * f.text.count ≤ 2^64
theorem not_target {target : BitVec 64} (low : Low fs) (apart : Through.Apart target fs) {f : Code} (mem : f ∈ fs) {i : Nat} (lt : i < f.text.count) : Layout.pc f.pc f.text i ≠ target := by
  have a := apart f mem
  have l := low f mem
  have e : Layout.pc f.pc f.text i = Layout.pc f.pc f.text 0 + BitVec.ofNat 64 (4 * i) := by simp [Layout.pc]
  intro same
  have n : target.toNat = (Layout.pc f.pc f.text 0).toNat + 4 * i := by
    rw [← same, e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- The plan has no row at the beginning of an assumed function. -/
theorem NoFar.of (only : OnlyThese plan fs) (low : Low fs) (apart : ∀ f ∈ fars, Through.Apart f.target fs) : NoFar plan fars := by
  intro f mem x row
  obtain ⟨c, known, i, lt, e⟩ := only _ _ row
  exact not_target low (apart f mem) known lt e.symm

/-- The beginning, for a function with assumed ones, without exits and vector registers. -/
theorem HeapRest.ends (own : Own) {far : Far} {more : List Far} {Good : (full : Bool) → History → State → Prop} (here : At E pc s) (snap : atSnap s out s)
    (rest : E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → HeapRest plan E scope (far :: more) own (Good true) s s [] pc out) :
    Ends false (far :: more) false [] none plan (fun _ => E) s scope Good :=
  fun _ low link => ((rest low link).start here snap).mono fun _ _ d => ⟨nofun, d⟩

/-- `same`: the bytes that our own steps may touch at this moment, in simpler words than `Header.scope`. -/
theorem HeapRest.known {touched : BitVec 64 → Prop} (apart : NoFar plan fars) (same : scope h = touched)
    (step : ∀ u, At E pc u → atSnap origin out u → ∃ n v next after, Run E n u v ∧ Recorded plan E touched n u v ∧ At E next v ∧ atSnap origin after v ∧ HeapRest plan E scope fars own Done s origin h next after) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  subst same
  intro u prev here snap
  obtain ⟨n, v, next, after, moved, log, there, snap', rest⟩ := step u here snap
  exact .own (n := n) (t := v) ⟨moved, .inl log⟩ (rest v ⟨apart.passed prev.passed log, low_trans prev.floats (low_run moved), prev.stays⟩ there snap')
theorem HeapRest.steps {touched : BitVec 64 → Prop} {next : BitVec 64} {after : StateSnap} {n : Nat} (apart : NoFar plan fars) (same : scope h = touched) (path : RecordedContractN plan E touched n pc next (atSnap origin out) (atSnap origin after))
    (rest : HeapRest plan E scope fars own Done s origin h next after) : HeapRest plan E scope fars own Done s origin h pc out := by
  subst same; exact .path apart path rest

/-- What the assumed function finds in its first state `v`: registers, stack pointer and memory of `out`; the page tables are those of `origin`, the entry or the last return. -/
structure First (origin : State) (out : StateSnap) (v : State) : Prop where
  walk : Walks (seeReset origin) (seeReset v)
  regs : v.regs.gpr = out.g
  sp : v.regs.SP_EL0 = out.sp
  mem : ∀ q, Untagged q → memory v q = out.V q

/-- What a return of a last jump says, whether the function may make system calls or not. -/
theorem kept_last {o : Outside} {signs : Bool} {c : Library.Contract} {room : Nat} {v d : State} (came : Library.Returned v.regs.gpr[30] v.regs.SP_EL0 d) (back : Kept o signs .last c E room v d own h) : BackSystem c E room v d own h o := by
  cases o with
  | system => exact back
  | quiet =>
    have b : Through.BackHome c E room v d := back
    exact ⟨.ofWalks b.walk, came.2, b.saved, b.float, fun q l _ => b.same q l, b.gives⟩

theorem taken_whole {o : Outside} {h : History} {v : State} {q : BitVec 64} (due : own.OwesBlock h v o) (d : o.allocates = true → own.Tidy h) (hit : own.Taken h v o q) : own.whole q := by
  cases o with
  | quiet => exact hit.elim
  | system b =>
    cases b with
    | none => exact hit.elim
    | gives => exact hit.elim
    | takes => exact due.taken_whole (d rfl) hit
    | moves | told => exact due.taken_whole (d rfl) hit

/-- FOR A HEADER WITHOUT AN ALLOCATOR: the way there with the rules of `Rest`, and from here on those of `HeapRest`, above all the last jump. -/
theorem Rest.ofHeap {touched : BitVec 64 → Prop} (rest : HeapRest plan E (fun _ => touched) fars own Done s s h pc out) : Rest plan E touched fars Done s h pc out :=
  fun u sofar here snap => rest u ⟨sofar.passed, sofar.floats, .ofWalks (.refl _)⟩ here snap

/-- What must be known of our function at a last `BR Xn` to `target`: x30 is our own return address again, and the stack is given back. -/
structure LastSite (E : Env) (s : State) (pc target : BitVec 64) (rn : BitVec 5) (room : Nat) (out : StateSnap) : Prop where
  code : E.code pc (Branch.BR.encode ⟨rn⟩)
  there : ∃ w, E.code target w
  register : rn.toNat < 31
  holds : out.g[rn.toNat] = target
  lr : out.g[30] = E.ret
  sp : out.sp = s.regs.SP_EL0
  stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room
  level : out.sp.toNat % 16 = 0

/-- THE END BY A JUMP through a pointer. The words are those of `HeapRest.call`: `assume` is `Assumption.Holds` for this place, `d` and `within` say that the heap is in order now; `d` only for a function that deals with blocks, for without an allocator the claim doesn't say it. `post`: for EVERY first state `v` and EVERY return `t` that can come: what the contract gives, how the library's
memory went on, registers and memory (`AfterHeap`), and that what was ours at the entry can still be used. Nothing is said about the bytes of a block that was taken back, and nothing about `errno`. -/
theorem HeapRest.jump {k room : Nat} {f : Far} {p : Place} {target : BitVec 64} {rn : BitVec 5} {c : Library.Contract} {signs : Bool} (good : E.Safe) (det : CodeDet E.code)
    (site : LastSite E s pc target rn room out) (hit : fars[k]? = some f) (entry : f.entry = .behind p) (aim : f.target = target) (same : f.own = own) (place : pc ∈ f.places .last)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q) (d : f.outside.allocates = true → own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind p) .last pc target h v → Owed E s (.behind p) .last target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) → Behaves f.outside signs .last c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, First origin out v → c.Owes room E v ∧ own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (post : ∀ v t record, First origin out v → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → AfterHeap room out (c.Changes v) ⟨t.regs.gpr, out.sp, none, memory t⟩ → t.regs._PC = E.ret → t.regs.SP_EL0 = s.regs.SP_EL0 → LowFloats s t → StaysFor own.leaves s t →
      Done (⟨k, v, t, record⟩ :: h) t) : HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, jumps, walk, regs, height, mem⟩ := Through.stepBr good det site.code site.there site.register site.holds here snap
  have first : First origin out v := ⟨walk, regs, height, mem⟩
  have home : v.regs.gpr[30] = E.ret := by rw [regs, site.lr]
  have top : v.regs.SP_EL0 = s.regs.SP_EL0 := height.trans site.sp
  have stays := prev.stays.trans (.ofWalks walk)
  obtain ⟨due, block, changes⟩ := owes v first
  obtain ⟨behaves, update⟩ := assume v ⟨u, prev.passed, here, jumps, stays⟩
    ⟨jumps.there, ⟨home, top⟩, by rw [height]; exact stays.budget site.stack fun q b => .inl (clear q b), by rw [height]; exact site.level⟩ due changes
  refine .last hit (by rw [here.1]; exact place) (by rw [entry, aim]; exact jumps) (fun no => by rw [entry] at no; cases no) top home (by rw [same]; exact behaves.1) ?_
  intro t record ret
  rw [same] at ret
  have came : Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t := by
    cases o : f.outside with
    | quiet => rw [o] at ret; exact ret.1.1
    | system => rw [o] at ret; exact ret.1
  have back := kept_last came (behaves.2 t record ret)
  refine post v t record first back.gives (update t record ret) ⟨rfl, ?_, ?_⟩ (came.1.trans home) (came.2.trans top) (low_trans (low_trans prev.floats (low_run jumps.step)) back.float) (stays.trans (back.stays.weaken ?_))
  · intro j hj ge ne
    refine (back.saved j hj ge ne).trans ?_
    simp only [regs]
  · intro q low has no far
    have atV : memory v q = out.V q := mem q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far
  · rintro q (no | err)
    · exact .inl ⟨fun b => no (within _ b), fun b => no (taken_whole block d b)⟩
    · exact .inr err
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
