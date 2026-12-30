/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
/-! A call through a pointer that makes a block larger or smaller, as `HeapRest.allocatorMove`; the caller also learns how our function came there, and that its view is the memory after the call.
Without the second nobody can show that the new block can still be read at the end, for only its first bytes are known. -/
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

theorem HeapRest.allocatorMoveView {k : Nat} {ptr : Place} {rn : BitVec 5} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)}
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
    (onNull : ∀ v t w, Through.Came E target pc origin out v →
      w.g[0] = 0#64 → arg 64 t 0 = 0#64 → own.Same h (⟨k, v, t, .none⟩ :: h) → w.V = memory t →
      StaysFor (own.Block h p) v t →
      StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) origin t →
      (∀ q, own.Block h p q → (memory v q).isSome = true → memory t q = memory v q) →
      AfterHeap room out (fun q => own.bytes h q ∨ (p ≠ 0#64 ∧ own.Block h p q)) w →
      StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, .none⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t w m, Through.Came E target pc origin out v → w.g[0] = arg 64 t 0 →
      own.New (⟨k, v, t, .none⟩ :: h) (fun q => own.bytes h q ∨ own.Block h p q)
        (fun r j => own.given h r j ∧ r ≠ p) t (arg 64 t 0) sz m al →
      (∀ j, own.given h p j → ∀ i < min j sz, (memory v (p + BitVec.ofNat 64 i)).isSome = true →
        w.V (arg 64 t 0 + BitVec.ofNat 64 i) = memory v (p + BitVec.ofNat 64 i)) →
      w.V = memory t →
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
      ⟨after.sp, after.saved, fun q lo has no far => after.same q lo has (fun ch => no (by
        rcases (is v).changes q ch with lib | taken
        · exact .inl lib
        · exact .inr ((takenIff q).mp taken))) far⟩
    have stays' : StaysFor (fun q => (¬ own.bytes h q ∧ ¬ (p ≠ 0#64 ∧ own.Block h p q)) ∨ Claim.bytes own.errno 4 q) origin t :=
      stays.weaken fun q hq => hq.imp_left fun ⟨h1, h2⟩ => ⟨h1, fun ht => h2 ((takenIff q).mp ht)⟩
    rcases go with ⟨zero, sameH, stayOld, copyOld⟩ | ⟨⟨m, fresh⟩, copied⟩
    · have whole_ := (StaysFor.ofWalks ent.walk).trans stayOld
      have stayOld := d.block_stays stayOld (p := p)
      rw [av0] at copyOld
      exact onNull v t w ent (by rw [regs]; exact zero) zero sameH mem stayOld whole_ copyOld after' stays'
    · rw [av0, av1] at fresh copied
      exact onNew v t w m ent (by rw [regs]; rfl) fresh (fun j g i hi there => by rw [mem]; exact copied j g i hi there) mem after' stays'
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
