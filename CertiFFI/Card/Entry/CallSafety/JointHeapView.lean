/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.JointSystemOwn
/-! A call of `malloc` whose block is handed on, also one that nobody has filled.
  `HeapRest.mallocView`   the view after the call is the memory after the call
  `HeapRest.mallocStays`  and what was ours before the call can still be used, for a block that is there already -/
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

variable {E : Env} {plan : AccessPlan} {s : State} {own : Own}

/-- As `mallocView`, and what lies outside of the library's memory can still be used: the last premise of both branches. -/
theorem HeapRest.mallocStays {scope : History → BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop}
    {origin : State} {h : History} {out : StateSnap} {pc target : BitVec 64} {room : Nat}
    {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)} {sz : BitVec 64}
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
    (onNull : ∀ v t record w, arg 64 v 0 = sz → w.g[0] = 0#64 → arg 64 t 0 = 0#64 → w.V = memory t →
      own.Same h (⟨k, v, t, record⟩ :: h) → AfterHeap room out (own.bytes h) w →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t record w m, arg 64 v 0 = sz → w.g[0] = arg 64 t 0 → w.V = memory t →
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
  · intro v t record w ent _ go regs mem after stays
    have av : arg 64 v 0 = sz := a0 ent
    rw [kind] at go
    have after' : AfterHeap room out (own.bytes h) w :=
      ⟨after.sp, after.saved, fun q lo has no far => after.same q lo has (fun c => no (((is v).changes q c).elim id False.elim)) far⟩
    have stays' := stays.weaken (Q := fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) fun q hit => hit.imp_left fun no => ⟨no, by rw [kind]; exact id⟩
    rcases go with ⟨zero, sameH⟩ | ⟨m, fresh⟩
    · exact onNull v t record w av (by rw [regs]; exact zero) zero mem sameH after' stays'
    · rw [Size.of, av] at fresh
      exact onNew v t record w m av (by rw [regs]; rfl) mem fresh after' stays'

/-- `malloc(x0)`, as `HeapRest.malloc`, and the caller also learns that its view is the memory after the call. So a block that nobody has filled can be handed on. -/
theorem HeapRest.mallocView {scope : History → BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop}
    {origin : State} {h : History} {out : StateSnap} {pc target : BitVec 64} {room : Nat}
    {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)} {sz : BitVec 64}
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
    (onNull : ∀ v t record w, arg 64 v 0 = sz → w.g[0] = 0#64 → arg 64 t 0 = 0#64 → w.V = memory t →
      own.Same h (⟨k, v, t, record⟩ :: h) → AfterHeap room out (own.bytes h) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t record w m, arg 64 v 0 = sz → w.g[0] = arg 64 t 0 → w.V = memory t →
      own.New (⟨k, v, t, record⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) sz.toNat m →
      AfterHeap room out (own.bytes h) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out :=
  HeapRest.mallocStays good det site hit entry aim same kind place clear d within is assume arg0
    (fun v t record w a b c mem sameH after _ => onNull v t record w a b c mem sameH after)
    (fun v t record w m a b mem fresh after _ => onNew v t record w m a b mem fresh after)

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
