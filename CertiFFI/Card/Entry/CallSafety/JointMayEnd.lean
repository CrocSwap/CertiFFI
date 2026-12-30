/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.JointHeapTail
/-! CALLS OF A FUNCTION THAT MAY END THE PROGRAM INSTEAD OF COMING BACK (`mayEnd` in its description).
The rules that say `May` (`HeapRest.callTellsMay`, `blrStaysMay`, `innerMay`, `tailMay`) are the ordinary ones with a weaker assumption: nobody assumes that a return comes, only what holds at each one.
Here: an allocator of the program that never answers NULL, as `xmalloc`. The proof has no way for NULL, and it needs none: with the word the allocator is assumed to end the program then.
WHAT IS OWED STAYS THE SAME: up to the call our own steps are certified as ever, the call must be a proper one (a size that is not 0 and fits), and after every return the rest is proved. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {s origin : State} {E : Env} {plan : AccessPlan} {own : Own} {h : History} {scope : History → BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop} {pc target : BitVec 64} {out : StateSnap} {room : Nat}

/-- What a return of such an allocator says: a new block, and zeros if it promises them. NULL is no answer. -/
theorem new_of_may {c : Library.Contract} {z : Size} {al : Align} {zeros : Bool} {v t : State} {k : Nat} {record : Dealt}
    (is : Says.IsWith c (Known.contract own h (.allocator (.gives z al) zeros true)) own h (.system (.gives z al)) v) (gives : c.Gives v t) (go : own.GoesOn h ⟨k, v, t, record⟩ (.system (.gives z al))) :
    (∃ m, own.New (⟨k, v, t, record⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) (z.of v) m al) ∧ (zeros = true → ∀ i < z.of v, memory t (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8) := by
  have said : arg 64 t 0 ≠ 0 ∧ (zeros = true → ∀ i < z.of v, memory t (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8) := is.gives t gives
  exact ⟨go.resolve_left fun no => said.1 no.1, said.2⟩

/-- `p = xmalloc(n)` by its place in the program (`BL`). One way goes on: with a new block of `sz` bytes at x0. -/
theorem HeapRest.xmalloc {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)} {z : Size} {al : Align} {zeros : Bool} {sz : Nat}
    (good : E.Safe) (det : CodeDet E.code) (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target) (same : f.own = own) (kind : f.outside = .system (.gives z al)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q) (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h (.allocator (.gives z al) zeros true)) own h (.system (.gives z al)) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v → Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Answers f.mayEnd f.outside false .call c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (size : ∀ v, PathCall.Entry E target pc origin out v → z.of v = sz ∧ z.fits v) (nz : sz ≠ 0)
    (onNew : ∀ v t record w m, PathCall.Entry E target pc origin out v → w.g[0] = arg 64 t 0 → own.New (⟨k, v, t, record⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) sz m al →
      (zeros = true → ∀ i < sz, w.V (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8) → w.V = memory t → AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) : HeapRest plan E scope fars own Done s origin h pc out := by
  refine HeapRest.callTellsMay (Also := fun _ _ _ => True) good det site hit entry aim same place clear d within
    (fun v came owed due changes => (assume v came owed due changes).imp_right fun go t record ret => ⟨go t record ret, trivial⟩) ?_ ?_
  · intro v ent
    refine ⟨(is v).owes room E ⟨fun e => nz ((size v ent).1.symm.trans e), (size v ent).2⟩ trivial, by rw [kind]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent gives go _ regs mem after stays
    rw [kind] at go stays
    obtain ⟨⟨m, fresh⟩, zero⟩ := new_of_may (is v) gives go
    rw [(size v ent).1] at fresh zero
    exact onNew v t record w m ent (by rw [regs]; rfl) fresh (fun yes => by rw [mem]; exact zero yes) mem
      ⟨after.sp, after.saved, fun q low has no far => after.same q low has (fun ch => no (((is v).changes q ch).elim id False.elim)) far⟩
      (stays.weaken fun q hq => hq.imp_left fun no => ⟨no, id⟩)

/-- The same through a pointer (`BLR`). -/
theorem HeapRest.xmallocBehind {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)} {z : Size} {al : Align} {zeros : Bool} {sz : Nat}
    (good : E.Safe) (det : CodeDet E.code) (site : Through.Site E targets s pc target rn room out) (there : ∃ i, E.code target i)
    (hit : fars[k]? = some f) (entry : f.entry = .behind ptr) (aim : f.target = target) (same : f.own = own) (kind : f.outside = .system (.gives z al)) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q) (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h (.allocator (.gives z al) zeros true)) own h (.system (.gives z al)) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.behind ptr) .call pc target h v → Owed E s (.behind ptr) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Answers f.mayEnd f.outside false .call c E room v own h ∧ ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (size : ∀ v, Through.Came E target pc origin out v → z.of v = sz ∧ z.fits v) (nz : sz ≠ 0)
    (onNew : ∀ v t record w m, Through.Came E target pc origin out v → w.g[0] = arg 64 t 0 → own.New (⟨k, v, t, record⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) sz m al →
      (zeros = true → ∀ i < sz, w.V (arg 64 t 0 + BitVec.ofNat 64 i) = some 0#8) → w.V = memory t → AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) : HeapRest plan E scope fars own Done s origin h pc out := by
  refine HeapRest.blrStaysMay good det site there hit entry aim same place clear d within assume ?_ ?_
  · intro v ent
    refine ⟨(is v).owes room E ⟨fun e => nz ((size v ent).1.symm.trans e), (size v ent).2⟩ trivial, by rw [kind]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent _ gives go regs mem after stays
    rw [kind] at go stays
    obtain ⟨⟨m, fresh⟩, zero⟩ := new_of_may (is v) gives go
    rw [(size v ent).1] at fresh zero
    exact onNew v t record w m ent (by rw [regs]; rfl) fresh (fun yes => by rw [mem]; exact zero yes) mem
      ⟨after.sp, after.saved, fun q low has no far => after.same q low has (fun ch => no (((is v).changes q ch).elim id False.elim)) far⟩
      (stays.weaken fun q hq => hq.imp_left fun no => ⟨no, id⟩)
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
