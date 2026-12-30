/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeapTail
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.ThroughCall
/-! A KNOWN function that we have called ends with a jump through a register (`BR Xn`) into an assumed function, which comes back into known code, to the address in x30. The address came from a pointer (`.behind`) or from a variable of the program (`.behindVar`).
`HeapRest.inner` is the same for a direct jump (`B`), `HeapRest.jump` for the last jump of our own function. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {s origin : State} {E : Env} {plan : AccessPlan} {own : Own} {scope : History → BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop} {h : History} {out : StateSnap} {pc : BitVec 64}

/-- What must be known at the `BR Xn` to `target`: the register holds the address, code stands there; x30 is `next`, where known code stands; and the stack below is lent. -/
structure InnerSite (E : Env) (s : State) (pc target next : BitVec 64) (rn : BitVec 5) (room : Nat) (out : StateSnap) : Prop where
  code : E.code pc (Branch.BR.encode ⟨rn⟩)
  there : ∃ w, E.code target w
  register : rn.toNat < 31
  holds : out.g[rn.toNat] = target
  lr : out.g[30] = next
  resume : ∃ w, E.code next w
  stack : ByteBudget E s (out.sp - BitVec.ofNat 64 room) room
  below : out.sp.toNat < s.regs.SP_EL0.toNat
  level : out.sp.toNat % 16 = 0

/-- The step of a pointer is the step of every entry that is one. -/
theorem Goes.ofJump {e : Entry} {target : BitVec 64} {u v : State} (pointer : e.pointer = true) (jumps : Through.Jumps E target u v) : Goes E e true target u v := by
  cases e with
  | at_ => cases pointer
  | behind => exact jumps
  | behindVar => exact jumps
theorem There.ofJump {e : Entry} {target : BitVec 64} {v : State} (pointer : e.pointer = true) (landed : Through.LandedByJump E target v) : There E e true target v := by
  cases e with
  | at_ => cases pointer
  | behind => exact landed
  | behindVar => exact landed

/-- THE JUMP THROUGH A POINTER OR A VARIABLE WITH WHICH A KNOWN FUNCTION ENDS. The words are those of `HeapRest.inner`. -/
theorem HeapRest.innerThrough {k room : Nat} {f : Far} {e : Entry} {target next : BitVec 64} {rn : BitVec 5} {c : Library.Contract} (good : E.Safe) (det : CodeDet E.code)
    (site : InnerSite E s pc target next rn room out) (hit : fars[k]? = some f) (entry : f.entry = e) (pointer : e.pointer = true) (aim : f.target = target) (same : f.own = own) (place : pc ∈ f.places .inner)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q) (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s e .inner pc target h v → Owed E s e .inner target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) → Behaves f.outside false .inner c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, First origin out v → c.Owes room E v ∧ own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, First origin out v → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t → AfterHeap room out (c.Changes v) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t → HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) next w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  intro u prev here snap
  obtain ⟨v, jumps, walk, regs, height, mem⟩ := Through.stepBr good det site.code site.there site.register site.holds here snap
  have first : First origin out v := ⟨walk, regs, height, mem⟩
  have link : v.regs.gpr[30] = next := by rw [regs, site.lr]
  have go : Goes E f.entry How.inner.jump f.target u v := by rw [entry, aim]; exact Goes.ofJump pointer jumps
  have stays := prev.stays.trans (.ofWalks walk)
  obtain ⟨due, block, changes⟩ := owes v first
  obtain ⟨behaves, update⟩ := assume v ⟨u, prev.passed, here, Goes.ofJump pointer jumps, stays⟩
    ⟨There.ofJump pointer jumps.there, by show ∃ w, E.code v.regs.gpr[30] w; rw [link]; exact site.resume, by rw [height]; exact stays.budget site.stack fun q b => .inl (clear q b), by rw [height]; exact site.level⟩ due changes
  have atPlace : u.regs._PC ∈ f.places .inner := by rw [here.1]; exact place
  refine .far (how := .inner) hit (by decide) atPlace go (fun no => by rw [entry, pointer] at no; cases no) (height ▸ site.below) (by rw [same]; exact behaves.1) ?_
  intro t record ret
  have passed := prev.passed.back (how := .inner) hit (by decide) atPlace go ret
  rw [same] at ret
  have kept : At E v.regs.gpr[30] t ∧ BackSystem c E room v t own h f.outside := by
    have b := behaves.2 t record ret
    revert b
    cases f.outside with
    | system => exact fun b => ⟨b.1, b.2.1⟩
    | quiet => exact fun b => kept_system (o := .quiet) b
  obtain ⟨ready, back⟩ := kept
  have continue_ : StaysFor own.leaves s t := stays.trans (back.stays.weaken (by
    rintro q (no | err)
    · exact .inl ⟨fun b => no (within _ b), fun b => no (block.taken_whole d b)⟩
    · exact .inr err))
  have stepStays := (StaysFor.ofWalks walk).trans back.stays
  let w : StateSnap := ⟨t.regs.gpr, out.sp, none, memory t⟩
  refine rest v t record w first back.gives (update t record ret) rfl rfl ⟨rfl, ?_, ?_⟩ stepStays t
    ⟨passed, low_trans (low_trans prev.floats (low_run jumps.step)) back.float, continue_⟩ (link ▸ ready) ⟨.refl _, rfl, back.sp.trans height, trivial, fun _ _ => rfl⟩
  · intro j hj ge ne
    exact (back.saved j hj ge ne).trans (by rw [regs])
  · intro q low has no far
    have atV : memory v q = out.V q := mem q low
    refine (back.same q low (by rwa [atV]) no ?_).trans atV
    unfold Library.Stack
    rw [height]
    exact far
/-- The same for a pointer in an argument or a struct. -/
theorem HeapRest.innerPointer {k room : Nat} {f : Far} {p : Place} {target next : BitVec 64} {rn : BitVec 5} {c : Library.Contract} (good : E.Safe) (det : CodeDet E.code)
    (site : InnerSite E s pc target next rn room out) (hit : fars[k]? = some f) (entry : f.entry = .behind p) (aim : f.target = target) (same : f.own = own) (place : pc ∈ f.places .inner)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q) (d : own.Tidy h) (within : own.Within h)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind p) .inner pc target h v → Owed E s (.behind p) .inner target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) → Behaves f.outside false .inner c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (owes : ∀ v, First origin out v → c.Owes room E v ∧ own.OwesBlock h v f.outside ∧ ∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q)
    (rest : ∀ v t record w, First origin out v → c.Gives v t → own.GoesOn h ⟨k, v, t, record⟩ f.outside → w.g = t.regs.gpr → w.V = memory t → AfterHeap room out (c.Changes v) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ own.Taken h v f.outside q) ∨ Claim.bytes own.errno 4 q) origin t → HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) next w) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  HeapRest.innerThrough good det site hit entry rfl aim same place clear d within assume owes rest
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
