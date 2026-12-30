/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeapThrough
/-! A call through a register (`BLR Xn`) of an assumed function whose address came from a pointer (`.behind`) or from a variable of the program (`.behindVar`).
`HeapRest.blrStays` is the same for a pointer alone. `HeapRest.mallocThrough` is `HeapRest.malloc` for such a call, as in `do_malloc(n)`. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {s origin : State} {E : Env} {plan : AccessPlan} {own : Own} {scope : History → BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop} {h : History} {out : StateSnap} {pc : BitVec 64}

theorem Goes.ofCall {e : Entry} {target : BitVec 64} {u v : State} (pointer : e.pointer = true) (calls : Through.Calls E target u v) : Goes E e false target u v := by
  cases e with
  | at_ => cases pointer
  | behind => exact calls
  | behindVar => exact calls
theorem There.ofCall {e : Entry} {target : BitVec 64} {v : State} (pointer : e.pointer = true) (landed : Through.Landed E target v) : There E e false target v := by
  cases e with
  | at_ => cases pointer
  | behind => exact landed
  | behindVar => exact landed

/-- The step of a pointer is the step of every entry that is one. The words are those of `HeapRest.blrStays`. -/
theorem HeapRest.callThrough {k : Nat} {e : Entry} {rn : BitVec 5} {f : Far} {c : Library.Contract} {target : BitVec 64} {room : Nat} {targets : List (BitVec 64)}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room out)
    (there : ∃ i, E.code target i)
    (hit : fars[k]? = some f) (entry : f.entry = e) (pointer : e.pointer = true) (aim : f.target = target)
    (same : f.own = own) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s e .call pc target h v →
      Owed E s e .call target room v → c.Owes room E v →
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
    HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, calls, walk, regs, height, mem⟩ :=
    Through.stepBlr good det site.code there site.hrn site.reg here snap
  have ev : Through.Came E target pc origin out v := ⟨calls.there, walk, regs, height, mem⟩
  have link := ev.link
  have go : Goes E f.entry false f.target u v := by rw [entry, aim]; exact Goes.ofCall pointer calls
  have stays := prev.stays.trans (.ofWalks walk)
  obtain ⟨due, block, changes⟩ := owes v ev
  obtain ⟨behaves, update⟩ := assume v ⟨u, prev.passed, here, Goes.ofCall pointer calls, stays⟩
    ⟨There.ofCall pointer calls.there, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume,
     by rw [height]; exact stays.budget site.stack fun q b => .inl (clear q b),
     by rw [height]; exact site.level⟩ due changes
  have atPlace : u.regs._PC ∈ f.places .call := by rw [here.1]; exact place
  refine .far (how := .call) hit (by decide) atPlace go (fun no => by rw [entry, pointer] at no; cases no)
    (height ▸ site.below) (by rw [same]; exact behaves.1) ?_
  intro t record ret
  have passed := prev.passed.back (how := .call) hit (by decide) atPlace go ret
  rw [same] at ret
  obtain ⟨ready, back⟩ := kept_system (behaves.2 t record ret)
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

private theorem AfterHeap.weaken {room : Nat} {w : StateSnap} {changes₁ changes₂ : BitVec 64 → Prop} (a : AfterHeap room out changes₁ w) (sub : ∀ q, changes₁ q → changes₂ q) : AfterHeap room out changes₂ w :=
  ⟨a.sp, a.saved, fun q low has no far => a.same q low has (fun c => no (sub q c)) far⟩

/-- `malloc(x0)` through a pointer or a variable: NULL (heap unchanged), or a new block of `m ≥ sz` bytes. -/
theorem HeapRest.mallocThrough {k : Nat} {e : Entry} {rn : BitVec 5} {f : Far} {c : Library.Contract} {target : BitVec 64} {room : Nat} {targets : List (BitVec 64)}
    {sz : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Through.Site E targets s pc target rn room out)
    (there : ∃ i, E.code target i)
    (hit : fars[k]? = some f) (entry : f.entry = e) (pointer : e.pointer = true) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.gives (.reg 0))) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h .malloc) own h (.system (.gives (.reg 0))) v)
    (assume : ∀ v, Comes (.system .none) fars own E s e .call pc target h v →
      Owed E s e .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = sz)
    (onNull : ∀ v t record w, arg 64 v 0 = sz → w.g[0] = 0#64 → arg 64 t 0 = 0#64 →
      own.Same h (⟨k, v, t, record⟩ :: h) →
      AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t record w m, arg 64 v 0 = sz → w.g[0] = arg 64 t 0 → w.V = memory t →
      own.New (⟨k, v, t, record⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) sz.toNat m →
      AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a0 := fun {v} (ent : Through.Came E target pc origin out v) => (ent.reg 0 (by decide) (by decide)).trans arg0
  refine HeapRest.callThrough good det site there hit entry pointer aim same place clear d within assume ?_ ?_
  · intro v _
    refine ⟨(is v).owes room E trivial trivial, by rw [kind]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent _ _ go regs mem after stays
    have av : arg 64 v 0 = sz := a0 ent
    rw [kind] at go stays
    have after' : AfterHeap room out (own.bytes h) w :=
      after.weaken fun q ch => ((is v).changes q ch).elim id False.elim
    have stays' : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun no => ⟨no, id⟩
    rcases go with ⟨zero, sameH⟩ | ⟨m, fresh⟩
    · exact onNull v t record w av (by rw [regs]; exact zero) zero sameH after' stays'
    · rw [Size.of, av] at fresh
      exact onNew v t record w m av (by rw [regs]; rfl) mem fresh after' stays'
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
