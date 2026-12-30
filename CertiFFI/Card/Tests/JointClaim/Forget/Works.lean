/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.After

/-! Both call instructions use the same free assumption. The theorem covers every plan and input in the statement. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety.Versions
open Fields
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Tests.Forget CertiFFI.Card.Tests.Forget.Steps.forget
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
variable {plan : AccessPlan} {E : Env} {s : State} {own : Own} {m : H.Held} {i j k : Nat}
  {t : StateSnap} {a b : BitVec 64} {V : Bytes}
variable {v u : State} {z w : StateSnap} {pc : BitVec 64}
open IsaWitness.Release.Export.KitMem (Untagged)

abbrev farFree (own : Own) (s : State) := release.far 0 own s
abbrev model (E : Env) (s : State) (own : Own) (m : H.Held) :=
  release.Holds () H.caller 0 own E s [CertiFFI.Card.Tests.Forget.code] (fars own s) (scope s m) 0

theorem getModel {h : Hidden H.guard} (p : prem plan E s own h m) :
    model E s own m ∧ own.Starts (hs s m) := by
  have eq : H.allAreas 0 s h 4624 m ++ H.errnoArea own = ours s m := by
    change H.allAreas 0 s h 4624 m ++ [] = _
    rw [List.append_nil,areas_eq]
  have mo : release.Holds () H.caller 0 own E s [CertiFFI.Card.Tests.Forget.code] (fars own s)
      (H.scope (H.allAreas 0 s h 4624 m ++ H.errnoArea own) (hs s m)) 0 := p.2.1.1
  rw [eq] at mo
  exact ⟨mo,(p.2.2.2.2.2.2.2.1 rfl).2⟩

theorem callRows (c : Context plan E s own m) (aim : ∃ i, E.code target i)
    (position : i = 16 ∨ i = 25) :
    Return.CallRow plan E (site image i) target ∧ (∃ w, E.code (site image i + 4#64) w) ∧
      site image i ∈ (farFree own s).places .call := by
  rcases position with rfl | rfl
  · refine ⟨⟨0x94001a98#32,6808#26,_,⟨c.placed.code 16 (by decide),aim,?_,?_,?_,?_,?_,?_⟩,
      c.placed.planAt 16 (by decide)⟩,⟨_,c.placed.code 17 (by decide)⟩,List.mem_cons_self ..⟩
    · exact continues_of_all (idxs := [16,25]) (words := Steps.forget.listing.words) (by decide +kernel) 16 (by decide)
    all_goals decide +kernel
  · refine ⟨⟨0x94001a8f#32,6799#26,_,⟨c.placed.code 25 (by decide),aim,?_,?_,?_,?_,?_,?_⟩,
      c.placed.planAt 25 (by decide)⟩,⟨_,c.placed.code 26 (by decide)⟩,
      List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    · exact continues_of_all (idxs := [16,25]) (words := Steps.forget.listing.words) (by decide +kernel) 25 (by decide)
    all_goals decide +kernel

theorem Ready.call (r : Ready s m k z) (c : Context plan E s own m) (h : Hit s m k)
    (mo : model E s own m) (st : own.Starts (hs s m))
    (low : E.ret.toNat < 2^55) (lr : lr0 s = E.ret) (pos : i = 16 ∨ i = 25) :
    Rest plan E s own m (Post E s own m) i z := by
  obtain ⟨aim,_,assumeFree⟩ := mo (show target ≠ 0#64 by decide)
  obtain ⟨row,resume,place⟩ := callRows c aim pos
  have siteOK : Library.Site plan E [target] s (site image i) target 4608 z := by
    refine ⟨row,List.mem_cons_self ..,resume,?_,?_,?_⟩
    · rw [r.sp,lent_eq]
      have b := c.stack.bytes.slice 0 4608 (by decide)
      simpa only [Nat.mul_zero,BitVec.add_zero] using b
    · rw [r.sp]; exact c.toFacts.frameLevel.1
    · rw [r.sp]; exact c.toFacts.frameLevel.2
  refine HeapRest.call (k := 0) (distance := 0x407590) (f := farFree own s) (c := contract own)
    c.good c.det siteOK rfl rfl rfl rfl place
    (fun q l => c.toFacts.stackFar (Library.lent_in (F := 16) r.sp l))
    c.heap.tidy st.within ?_ ?_ ?_
  · intro v comes owed due reach
    rcases pos with rfl | rfl
    · exact (assumeFree .call 0x400b30 (List.mem_cons_self ..) [] v comes owed due (fun _ => reach)).imp_right fun g t r x => (g t r x).1
    · exact (assumeFree .call 0x400b54 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) [] v comes owed due (fun _ => reach)).imp_right fun g t r x => (g t r x).1
  · intro v ent
    have owe := h.due c.toFacts st (r.arg0 ent)
    refine ⟨⟨trivial,owe⟩,owe,?_⟩
    intro q ch
    exact ch.imp_right Or.inl
  · intro v u record w ent _ _ _ _ after
    exact (r.freed h c.toFacts st ent after u record).resume c h low lr pos

theorem onHit (c : Context plan E s own m) (mo : model E s own m) (st : own.Starts (hs s m))
    (low : E.ret.toNat < 2^55) (lr : lr0 s = E.ret) :
    OnHit plan E s own m (Post E s own m) := by
  intro k t r eq
  obtain ⟨yes,give⟩ := c.toFacts.hit r.lt r.ear eq
  obtain ⟨i,z,pos,ready,path⟩ := toCall c r eq
  exact HeapRest.path c.awayPlan path (ready.call c ⟨r.lt,yes,give⟩ mo st low lr pos)

theorem works : WorksJoint H ((), ()) 0 allowed (fun _ _ => 4624) none value handed := by
  refine ⟨nofun,?_⟩
  intro plan E s l g d here own h m
  dsimp only
  intro p
  have c := contextOf p l g d
  obtain ⟨mo,st⟩ := getModel p
  have eq : H.allAreas 0 s h 4624 m ++ H.errnoArea own = ours s m := by
    change H.allAreas 0 s h 4624 m ++ [] = _
    rw [List.append_nil,areas_eq]
  rw [eq]
  intro _ low lr
  exact HeapRest.start here (startSnap s) (searchRest c (onMiss c low lr) (onHit c mo st low lr))
