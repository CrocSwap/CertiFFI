/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.NotFound

/-! The first patch writes next to the predecessor or to first. The second writes prev to the successor or to last. All locations use entry addresses even after a link changes. -/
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
variable {o d n w : Nat} {p q x y : BitVec 64} {U : Bytes}

def put (V : Bytes) (p : BitVec 64) (n : Nat) (x : BitVec (n*8)) : Bytes :=
  patch V p n (fun j => x.extractLsb' (8*j) 8)

theorem putEffect (V : Bytes) (p : BitVec 64) (n : Nat) (x : BitVec (n*8)) :
    Effect V (put V p n x) p n := fun _ h => ite_eq_right (Nat.not_lt.mpr h)

theorem putView (V : Bytes) (p : BitVec 64) (n : Nat) (x : BitVec (n*8)) (small : n < 2^64) :
    wordView (put V p n x) p n x := by
  intro j hj
  unfold put patch
  rw [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),ite_eq_left hj]

structure Loc (s : State) (m : H.Held) (i o : Nat) (p : BitVec 64) (n : Nat) : Prop where
  area : ∃ A, Slot (ours s m) i A ∧ o+n ≤ A.size ∧ p = A.start + BitVec.ofNat 64 o

theorem Loc.other (l : Loc s m i o p n) (old : OthersUnchanged s (ours s m) V)
    (x : BitVec (n*8)) : OthersUnchanged s (ours s m) (put V p n x) := by
  obtain ⟨A,u,fit,rfl⟩ := l.area
  exact old.store u.mem u.wr fit (putEffect _ _ _ _)

theorem Loc.same (ap : ApartAll [] (ours s m)) (l : Loc s m i o p n) (r : Loc s m j d q w)
    (ne : i ≠ j ∨ o+n ≤ d ∨ d+w ≤ o) (eff : Effect V U p n) : SameOn V U q w := by
  obtain ⟨A,u,fit,rfl⟩ := l.area
  obtain ⟨B,v,fit',rfl⟩ := r.area
  by_cases e : i = j
  · subst j
    have eq := u.get.symm.trans v.get
    subst B
    exact eff.keep (apart_within _ fit fit' (by have := u.low; omega) (by omega))
  · exact (eff.keep (u.sep v ap e fit)).slice d w fit'

/-- An aligned field reads the new word precisely when its slot and offset match the patch. -/
theorem Loc.view (ap : ApartAll [] (ours s m)) (l : Loc s m i o p 8) (r : Loc s m j d q 8)
    (ox : o % 8 = 0) (dx : d % 8 = 0)
    (old : wordView V q 8 y) (x : BitVec 64) :
    wordView (put V p 8 x) q 8 (if i = j ∧ o = d then x else y) := by
  split
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨A,u,_,rfl⟩ := l.area
    obtain ⟨B,v,_,rfl⟩ := r.area
    have eq := u.get.symm.trans v.get
    subst B
    exact putView _ _ _ _ (by decide)
  · have z := l.same ap r (by omega) (putEffect V p 8 x)
    exact fun j hj => (z j hj).trans (old j hj)

theorem Facts.locHead (c : Facts E s own m) (fit : o+8 ≤ 16) :
    Loc s m 1 o (ends.base s + BitVec.ofNat 64 o) 8 :=
  ⟨headA s,c.headSlot,fit,rfl⟩
theorem Facts.locNode (c : Facts E s own m) (hi : i < (nodes m).length) (fit : o+8 ≤ 24) :
    Loc s m (i+2) o (ptr s i + BitVec.ofNat 64 o) 8 :=
  ⟨nodeA s i,c.nodeSlot hi,fit,rfl⟩

theorem nextAt (hi : i < (nodes m).length) : nextOf (nodes m) i = (nodes m)[i].next := by
  simp [nextOf,hi]
theorem prevAt (hi : i < (nodes m).length) : prevOf (nodes m) i = (nodes m)[i].prev := by
  simp [prevOf,hi]
abbrev beforeK (m : H.Held) (k : Nat) := prevOf (nodes m) k
abbrev afterK (m : H.Held) (k : Nat) := nextOf (nodes m) k
abbrev newFirst (m : H.Held) (k : Nat) := if k = 0 then afterK m k else firstOf m
abbrev newLast (m : H.Held) (k : Nat) := if k+1 = (nodes m).length then beforeK m k else lastAt m

theorem Facts.prev (c : Facts E s own m) (hk : k < (nodes m).length) :
    beforeK m k = if k = 0 then 0 else ptr s (k-1) := by
  have h := c.ok.2.1
  rw [(range_around hk).1] at h
  have r := Stands.back_of h
  rw [List.getLast?_range] at r
  split
  · rename_i z; rw [ite_eq_left z] at r; exact r
  · rename_i z; rw [ite_eq_right z] at r; exact r.trans (c.addr (by omega))

theorem Facts.succ (c : Facts E s own m) (hk : k < (nodes m).length) :
    afterK m k = ptr s (k+1) := (nextAt hk).trans (c.next hk)

/-- The predecessor of item k occupies slot k + 1 when k is positive. At k = 0 that same slot number denotes the header. -/
def fw (s : State) (m : H.Held) (k : Nat) :=
  if k = 0 then ends.base s + 0#64 else beforeK m k + 8#64
def bw (s : State) (m : H.Held) (k : Nat) :=
  if k+1 = (nodes m).length then ends.base s + 8#64 else afterK m k + 0#64
abbrev fi (k : Nat) := k+1
abbrev fo (k : Nat) := if k = 0 then 0 else 8
abbrev bi (m : H.Held) (k : Nat) := if k+1 = (nodes m).length then 1 else k+3
abbrev bo (m : H.Held) (k : Nat) := if k+1 = (nodes m).length then 8 else 0
abbrev storeF (s : State) (m : H.Held) (k : Nat) (V : Bytes) := put V (fw s m k) 8 (afterK m k)
abbrev storeB (s : State) (m : H.Held) (k : Nat) (V : Bytes) := put V (bw s m k) 8 (beforeK m k)
abbrev stores (s : State) (m : H.Held) (k : Nat) (V : Bytes) := storeB s m k (storeF s m k V)

theorem Facts.forward (c : Facts E s own m) (hk : k < (nodes m).length) :
    Loc s m (fi k) (fo k) (fw s m k) 8 ∧ SpanAt (scope s m []) (fw s m k) 8 8 ∧ WriteNormalOK E s (fw s m k) 8 := by
  unfold fw fi fo
  by_cases h : k = 0
  · subst k
    exact ⟨c.locHead (o := 0) (by decide),inScope (c.head.span c.headSlot.mem (off := 0) (by decide) (by decide) (by decide)),
      c.head.store (by decide) (off := 0) (by decide)⟩
  · rw [ite_eq_right h,ite_eq_right h,c.prev hk,ite_eq_right h,show k+1 = k-1+2 by omega]
    have lt : k-1 < (nodes m).length := by omega
    have g := c.list.each _ lt
    exact ⟨c.locNode lt (o := 8) (by decide),inScope (g.span (c.nodeSlot lt).mem (off := 8)
      (show 8+8 ≤ 24 by decide) (show 8%8 = 0 by decide) (by decide)),
      g.store (show items.node.use ≠ .read by decide) (off := 8) (show 8+8 ≤ 24 by decide)⟩

theorem Facts.backward (c : Facts E s own m) (hk : k < (nodes m).length) :
    Loc s m (bi m k) (bo m k) (bw s m k) 8 ∧ SpanAt (scope s m []) (bw s m k) 8 8 ∧ WriteNormalOK E s (bw s m k) 8 := by
  unfold bw bi bo
  by_cases h : k+1 = (nodes m).length
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    exact ⟨c.locHead (o := 8) (by decide),inScope (c.head.span c.headSlot.mem (off := 8) (by decide) (by decide) (by decide)),
      c.head.store (by decide) (off := 8) (by decide)⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,c.succ hk]
    have lt : k+1 < (nodes m).length := by omega
    have g := c.list.each _ lt
    exact ⟨c.locNode lt (o := 0) (by decide),inScope (g.span (c.nodeSlot lt).mem (off := 0)
      (show 0+8 ≤ 24 by decide) (show 8%8 = 0 by decide) (by decide)),
      g.store (show items.node.use ≠ .read by decide) (off := 0) (show 0+8 ≤ 24 by decide)⟩

theorem Facts.views (c : Facts E s own m) (hk : k < (nodes m).length)
    (l : Loc s m i o p 8) (al : o%8 = 0) (v : wordView V p 8 x) :
    wordView (stores s m k V) p 8
      (if bi m k = i ∧ bo m k = o then beforeK m k else
        if fi k = i ∧ fo k = o then afterK m k else x) := by
  have vf := (c.forward hk).1.view c.apart l (by unfold fo; split <;> decide) al v (afterK m k)
  exact (c.backward hk).1.view c.apart l (by unfold bo; split <;> decide) al vf (beforeK m k)


theorem headWritten (va : wordView V (ends.base s + 0#64) 8 a)
    (vb : wordView V (ends.base s + 8#64) 8 b) :
    WrittenBlock s ends V (#v[a],#v[b],()) := by
  refine ⟨⟨?_,?_,trivial⟩,⟨fun _ _ => by exact .inl rfl,fun _ _ => by exact .inl rfl,trivial⟩,?_⟩
  · intro j hj; have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j; exact va
  · intro j hj; have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j; exact vb
  · intro _ j hj h
    exfalso; apply h
    change j < 16 at hj
    simp [inPart]; omega

theorem nodeWritten (i : Nat) (va : wordView V (ptr s i + 0#64) 8 a)
    (vb : wordView V (ptr s i + 8#64) 8 b) (vx : wordView V (ptr s i + 16#64) 8 x) :
    WrittenBlock s (items.at i) V (item a b x) := by
  refine ⟨⟨?_,?_,?_,trivial⟩,⟨fun _ _ => by exact .inl rfl,fun _ _ => by exact .inl rfl,fun _ _ => by exact .inl rfl,trivial⟩,?_⟩
  · intro j hj; have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j; exact va
  · intro j hj; have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j; exact vb
  · intro j hj; have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j; exact vx
  · intro _ j hj h
    exfalso; apply h
    change j < 24 at hj
    change inPart items.node.parts j
    simp [inPart]; omega

theorem viewEq (h : wordView V p 8 x) (e : x = y) : wordView V p 8 y := e ▸ h

theorem Facts.unlinkHead (c : Facts E s own m) (hk : k < (nodes m).length)
    (old : WrittenBlock s ends V (#v[firstOf m], #v[lastAt m], ())) :
    WrittenBlock s ends (stores s m k V) (#v[newFirst m k],#v[newLast m k],()) := by
  have va := c.views hk (c.locHead (o := 0) (by decide)) (by decide)
    (x := firstOf m) (old.1.1 0 (by decide))
  have vb := c.views hk (c.locHead (o := 8) (by decide)) (by decide)
    (x := lastAt m) (old.1.2.1 0 (by decide))
  apply headWritten
  · apply viewEq va
    unfold newFirst bi bo fi fo
    repeat
      first | rfl | omega | split
  · apply viewEq vb
    unfold newLast bi bo fi fo
    repeat
      first | rfl | omega | split

theorem Facts.unlinkList (c : Facts E s own m) (hk : k < (nodes m).length)
    (old : ListAfter items s V (nodes m).length (nodes m)) :
    ListAfter items s (stores s m k V) (nodes m).length (unlinked (nodes m) k) := by
  refine ⟨by simp [unlinked],?_⟩
  intro i hi
  have h : i < (nodes m).length := by simpa [unlinked] using hi
  have z := (old.2 i h).1
  have va := c.views hk (c.locNode h (o := 0) (by decide)) (by decide)
    (x := (nodes m)[i].prev) ((fieldPrev _).view z)
  have vb := c.views hk (c.locNode h (o := 8) (by decide)) (by decide)
    (x := (nodes m)[i].next) ((fieldNext _).view z)
  have vx := c.views hk (c.locNode h (o := 16) (by decide)) (by decide)
    (x := (nodes m)[i].data) ((fieldData _).view z)
  unfold unlinked at hi ⊢
  rw [List.getElem_mapIdx]
  apply nodeWritten
  · apply viewEq va
    unfold bi bo fi fo
    repeat
      first | rfl | omega | split
  · apply viewEq vb
    unfold bi bo fi fo
    repeat
      first | rfl | omega | split
  · apply viewEq vx
    unfold bi bo fi fo
    repeat
      first | rfl | omega | split

theorem Facts.unlink (c : Facts E s own m) (hk : k < (nodes m).length)
    (old : Described s m (firstOf m) (lastAt m) (nodes m) V) :
    Described s m (newFirst m k) (newLast m k) (unlinked (nodes m) k) (stores s m k V) :=
  ⟨c.unlinkHead hk old.1,c.unlinkList hk old.2⟩

/-- Relate the index tests in unlinked to the prefix and suffix used by InOrder.takeOut. -/
theorem Facts.removed (c : Facts E s own m) (hk : k < (nodes m).length) :
    Stands (at_ m) (nextOf (unlinked (nodes m) k)) (prevOf (unlinked (nodes m) k))
      (newFirst m k) 0 (without (nodes m).length k) ∧
    newLast m k = lastOf (at_ m) (without (nodes m).length k) := by
  obtain ⟨stand,last⟩ := c.ok.2.takeOut hk
  have e : List.range' (k+1) ((nodes m).length-k-1) = [] ↔ k+1 = (nodes m).length := by
    rw [← List.length_eq_zero_iff,List.length_range']; omega
  simp only [firstWithout,List.range_eq_nil] at stand
  simp only [lastWithout,e] at last
  refine ⟨stand.congr ?_,last⟩
  intro j hj
  have lt := List.mem_range.mp (List.mem_filter.mp hj).1
  have h : j < (unlinked (nodes m) k).length := by simpa [unlinked] using lt
  unfold nextOf prevOf nextWithout prevWithout
  simp only [List.getElem?_eq_getElem h,List.getElem?_eq_getElem hk,List.getElem?_eq_getElem lt,
    Option.map_some,Option.getD_some, List.getLast?_range, List.head?_range']
  unfold unlinked at h ⊢
  rw [List.getElem_mapIdx]
  change (if j+1 = k then afterK m k else (nodes m)[j].next) = _ ∧
    (if j = k+1 then beforeK m k else (nodes m)[j].prev) = _
  rw [show afterK m k = _ from nextAt hk,show beforeK m k = _ from prevAt hk]
  constructor
  · by_cases z : k = 0
    · subst k; simp
    · simp only [ite_eq_right z, Option.some.injEq, show k - 1 = j ↔ j+1 = k by omega]
  · by_cases z : (nodes m).length-k-1 = 0
    · simp [z,show j ≠ k+1 by omega]
    · simp [z,eq_comm]

theorem Facts.hitValue (c : Facts E s own m) (hk : k < (nodes m).length)
    (yes : firstWith ((nodes m).map Item.data) (key s) = some k) :
    value (H.seen s) m (returned 1 (newFirst m k) (newLast m k) (unlinked (nodes m) k) [ptr s k]) := by
  unfold value
  rw [show firstWith ((nodes m).map Item.data) ((H.seen s).x 1) = some k from yes]
  refine ⟨?_,c.removed hk⟩
  rw [c.addr (Nat.le_of_lt hk)]
