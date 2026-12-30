/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Branch

/-! The free contract permits changes in the library and in the whole allocation. AwayOr and the separate stack budget protect the surviving nodes and saved registers. -/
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
abbrev target := 0x407590#64
abbrev contract (own : Own) := release.contract () H.caller 0 own []
abbrev history (v u : State) (record : Dealt) : History := [⟨0,v,u,record⟩]
/-- atSnap constrains only untagged addresses. Use entry bytes elsewhere to witness Others. -/
abbrev finalMem (s : State) (V : Bytes) := mixed Untagged V (memory s)

structure Hit (s : State) (m : H.Held) (k : Nat) : Prop where
  lt : k < (nodes m).length
  yes : firstWith ((nodes m).map Item.data) (key s) = some k
  give : hs s m = [(ptr s k,24)]

theorem Hit.due (h : Hit s m k) (c : Facts E s own m) (st : own.Starts (hs s m))
    (eq : arg 64 v 0 = ptr s k) : own.OwesBlock [] v release.outside := by
  right
  rw [eq]
  exact (c.heap.accounted st).ours (n := 24) (by rw [h.give]; exact List.mem_cons_self ..)

theorem Ready.arg0 (r : Ready s m k z) (ent : PathCall.Entry E target pc s z v) :
    arg 64 v 0 = ptr s k := by
  change v.regs.gpr[0] = _
  exact (ent.regs.regs 0 (by decide) (by decide)).trans r.x0

theorem putPresent {p q : BitVec 64} {n : Nat} {x : BitVec (n*8)} (h : (V q).isSome = true) :
    (put V p n x q).isSome = true := by
  unfold put patch
  split
  · rfl
  · exact h

theorem Facts.argBytes (c : Facts E s own m) {q : BitVec 64} (h : InAreas (args s m) q) :
    Untagged q ∧ (edited s m k q).isSome = true := by
  suffices Untagged q ∧ (memory s q).isSome = true from
    ⟨this.1,putPresent (putPresent (putPresent this.2))⟩
  obtain ⟨A,ha,hq⟩ := h
  rcases List.mem_cons.mp ha with e | e
  · subst A
    obtain ⟨j,hj,rfl⟩ := hq
    exact ⟨heap_low c.head.low hj,(c.head.read (.inr rfl)).1.present j hj⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
    obtain ⟨j,hj,rfl⟩ := hq
    have g := c.list.each _ (List.mem_range.mp hi)
    exact ⟨heap_low g.low hj,(g.read (.inr rfl)).1.present j hj⟩

structure Freed (own : Own) (s : State) (m : H.Held) (k : Nat) (v u : State) (record : Dealt) (w : StateSnap) : Prop where
  sp : w.sp = frame s
  rest : preserved s w.g
  back : H.gone (hs s m) (history v u record) = [(ptr s k,24)]
  still : H.still (hs s m) (history v u record) = []
  other : Others H.outside H.library own s (ours s m) (finalMem s w.V) []
  mem : But [(ptr s k,24)] (Described s m (newFirst m k) (newLast m k) (unlinked (nodes m) k)) (finalMem s w.V)
  slot : wordView w.V (frame s) 16 (pair (fp s) (lr0 s))

theorem Hit.historyEq (h : Hit s m k) (c : Facts E s own m) (eq : arg 64 v 0 = ptr s k) (u : State) (record : Dealt) :
    H.gone (hs s m) (history v u record) = [(ptr s k,24)] ∧ H.still (hs s m) (history v u record) = [] := by
  have ne : arg 64 v 0 ≠ 0 := eq ▸ c.list.ends.1 _ h.lt
  have e : H.took (history v u record) = [ptr s k] := by
    change (if arg 64 v 0 = 0 then [] else [arg 64 v 0]) ++ [] = _
    rw [ite_eq_right ne,eq]; rfl
  rw [Header.gone,Header.still,e,h.give]
  simp

theorem frameNotLent (sp : z.sp = frame s) {q : BitVec 64} (h : Claim.bytes (frame s) 16 q) :
    ¬ Library.Lent 4608 z q := by
  obtain ⟨i,hi,rfl⟩ := h
  rintro ⟨j,hj,eq⟩
  rw [sp,lent_eq,frame_eq,BitVec.add_assoc,← BitVec.ofNat_add] at eq
  have e := congrArg (fun x => (x - below s 4624).toNat) eq
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat] at e
  omega

/-- But.free preserves the described contents up to the missing node. The separate word view is needed by both return paths. -/
theorem Ready.freed (r : Ready s m k z) (h : Hit s m k) (c : Facts E s own m)
    (st : own.Starts (hs s m)) (ent : PathCall.Entry E target pc s z v)
    (after : AfterHeap 4608 z ((contract own).Changes v) w) (u : State) (record : Dealt) :
    Freed own s m k v u record w := by
  have whole : ∀ q, (contract own).Changes v q → own.whole q := by
    intro q ch
    rcases ch with b | b
    · exact st.within _ b
    · exact (h.due c st (r.arg0 ent)).taken_whole c.heap.tidy b
  obtain ⟨back,still⟩ := h.historyEq c (r.arg0 ent) u record
  refine ⟨after.sp.trans r.sp,?_,back,still,?_,?_,?_⟩
  · intro j hj ge ne ne'
    exact (after.saved j hj ge ne').trans (r.rest j hj ge ne ne')
  · intro q has out lib
    have no : ¬ own.whole q := fun b => by
      obtain ⟨_,hm,_⟩ := lib rfl b
      contradiction
    by_cases low : Untagged q
    · rw [finalMem,mixed_in low]
      have eq := c.unchanged h.lt q out
      have old : z.V q = memory s q := by rw [r.mem,eq]
      exact (after.same q low (by rwa [old]) (fun ch => no (whole q ch))
        (fun l => out _ c.stackSlot.mem rfl (Library.lent_in (F := 16) r.sp l))).trans old
    · exact mixed_out low
  · have old := c.unlink h.lt c.spilled
    apply (But.start old).free describeOnly (fun _ ⟨_,mem,_⟩ => nomatch mem)
    intro q a no
    obtain ⟨low,has⟩ := c.argBytes (k := k) a
    have far : ¬ own.whole q := by
      rcases c.away.split (q := q) (by
        obtain ⟨A,ha,xa⟩ := a
        exact ⟨A,List.mem_cons_of_mem _ ha,xa⟩) with e | b
      · exact e
      · rw [h.give] at b; exact False.elim (no b)
    rw [finalMem,mixed_in low,show stores s m k (spill s) = z.V from r.mem.symm]
    exact after.same q low (by rwa [r.mem]) (fun ch => far (whole q ch))
      (fun l => c.offStack a (Library.lent_in (F := 16) r.sp l))
  · intro j hj
    have b : Claim.bytes (frame s) 16 (frame s + BitVec.ofNat 64 j) := ⟨j,hj,rfl⟩
    have old := c.spillKept h.lt j hj
    rw [← r.mem] at old
    exact (after.same _ (heap_low c.frameBudget.low hj) (by rw [old]; rfl)
      (fun ch => c.stackFar (frame_mem b) (whole _ ch)) (frameNotLent r.sp b)).trans old


theorem Freed.perm {record : Dealt} (f : Freed own s m k v u record w) (c : Facts E s own m) (h : Hit s m k)
    (grant : ByteBudget E u (frame s) 16) :
    SpanAt (scope s m (history v u record)) w.sp 16 8 ∧ stackOK w.sp 31 ∧
      ReadOK u w.V w.sp 16 (pair (fp s) (lr0 s)) := by
  rw [f.sp]
  refine ⟨⟨grant.low,by have := c.frameLevel.2; omega,?_⟩,?_,⟨f.slot,grant.normal,grant.low⟩⟩
  · intro j hj
    have b := frame_mem (s := s) (q := frame s + BitVec.ofNat 64 j) ⟨j,hj,rfl⟩
    left
    refine ⟨⟨_,c.stackSlot.mem,b⟩,?_⟩
    rw [Facts.exactArea h.give]
    exact c.stackSlot.disjoint (c.nodeSlot h.lt) c.apart (by omega) b
  · intro _
    have a := grant.alignBits 0 (by decide)
    simpa only [Nat.mul_zero,BitVec.add_zero] using a

abbrev popped (s : State) (w : StateSnap) := path8.out image w (fp s) (lr0 s)
theorem popRegs (w : StateSnap) (s : State) :
    (popped s w).g = ((w.g.setIfInBounds 0 1#64).setIfInBounds 29 (fp s)).setIfInBounds 30 (lr0 s) := by
  have one (g : G) : IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,1,0⟩ g = 1#64 := by
    simp [IsaWitness.Release.Export.KitL1.moveWideG, MoveWide.moveResult,
      show (ArmFull.MoveWideOp.MoveWideOp_Z == .MoveWideOp_K) = false from rfl,
      show (ArmFull.MoveWideOp.MoveWideOp_Z == .MoveWideOp_N) = false from rfl]
    decide +kernel
  dsimp only [popped,path8.out,path8.after18,path8.after17]
  rw [one]

theorem Freed.keeps {record : Dealt} (f : Freed own s m k v u record w) : H.Keeps s (popped s w).g := by
  rw [popRegs]
  intro j hj ge ne
  change 18 ≤ j at ge
  by_cases e : j = 30
  · subst j; simp [lr0]
  rw [Vector.getElem_setIfInBounds_ne _ (Ne.symm e)]
  by_cases a : j = 29
  · subst j; simp [fp]
  rw [Vector.getElem_setIfInBounds_ne _ (Ne.symm a),Vector.getElem_setIfInBounds_ne _ (by omega)]
  exact f.rest j hj (by omega) a e

theorem Freed.post {record : Dealt} (f : Freed own s m k v u record w) (c : Facts E s own m) (h : Hit s m k)
    {out : State} (stop : out.regs._PC = E.ret) (floats : Library.LowFloats s out)
    (stay : StaysFor own.leaves s u) (snap : atSnap u (popped s w) out) :
    Post E s own m (history v u record) out := by
  let z' : StateSnap := { popped s w with V := finalMem s w.V }
  have snap' : atSnap u z' out := ⟨snap.1,snap.2.1,snap.2.2.1,snap.2.2.2.1,
    fun q l => (snap.2.2.2.2 q l).trans (mixed_in l).symm⟩
  refine postReturn stop floats stay snap' ?_ f.keeps ?_ (c.hitValue h.lt h.yes) ?_ f.still ?_ f.other ?_
  · change w.sp + 16#64 = _
    rw [f.sp]; exact BitVec.sub_add_cancel _ _
  · change (popped s w).g[0].extractLsb' 0 32 = _
    rw [popRegs]
    simp
  · rfl
  · rw [f.back]; rfl
  · rw [f.back]
    apply But.holdsBut
    obtain ⟨W,eq,d⟩ := f.mem
    exact ⟨W,eq,d.holds own⟩

abbrev TailRest (plan : AccessPlan) (E : Env) (s : State) (own : Own) (m : H.Held) (v u : State) (record : Dealt) :=
  HeapRest plan E (scope s m) (fars own s) own (Post E s own m) s u (history v u record)

theorem Freed.finish {record : Dealt} (f : Freed own s m k v u record w) (c : Context plan E s own m)
    (h : Hit s m k) (low : E.ret.toNat < 2^55) (lr : lr0 s = E.ret)
    (row : Return.RetRow plan E pc) :
    TailRest plan E s own m v u record pc (popped s w) := by
  apply HeapRest.finish c.good c.det row low
  · rw [popRegs]; simpa using lr
  · exact fun _ => f.post c.toFacts h

theorem Freed.resume {record : Dealt} (f : Freed own s m k v u record w) (c : Context plan E s own m)
    (h : Hit s m k) (low : E.ret.toNat < 2^55) (lr : lr0 s = E.ret)
    (place : i = 16 ∨ i = 25) :
    TailRest plan E s own m v u record (site image i + 4#64) w := by
  refine HeapRest.grant c.toFacts.frameBudget (fun _ b => c.toFacts.stackFar (frame_mem b)) ?_
  intro grant
  obtain ⟨a,b,d⟩ := f.perm c.toFacts h grant
  rcases place with rfl | rfl
  · have row : Return.RetRow plan E (site image 19) :=
      ⟨c.placed.code 19 (by decide),_,c.placed.planAt 19 (by decide)⟩
    have p := path8.body c.placed c.good c.det u (scope s m (history v u record)) w (fp s) (lr0 s) a b d
    exact HeapRest.path c.awayPlan p (f.finish c h low lr row)
  · have row : Return.RetRow plan E (site image 28) :=
      ⟨c.placed.code 28 (by decide),_,c.placed.planAt 28 (by decide)⟩
    have p := path9.body c.placed c.good c.det u (scope s m (history v u record)) w (fp s) (lr0 s) a b d
    exact HeapRest.path c.awayPlan p (f.finish c h low lr row)
