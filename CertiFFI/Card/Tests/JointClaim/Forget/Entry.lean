/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Fields
import CertiFFI.Card.Entry.CallSafety.JointHeapRules
import CertiFFI.Card.Entry.CallSafety.ListClaimRules

/-! The entry facts follow from the joint premises. Slots 0 and 1 describe the stack and the list header. Node i occupies slot i + 2. -/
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

abbrev ptr (s : State) (i : Nat) := (items.chain.place i).address s
abbrev key (s : State) := (H.seen s).x 1
abbrev hs (s : State) (m : H.Held) := handed (H.seen s) m
def stackA (s : State) : Area := ⟨true, below s 4624, 4624⟩
def headA (s : State) : Area := ⟨true, ends.base s, 16⟩
def nodeA (s : State) (i : Nat) : Area := ⟨true, ptr s i, 24⟩
def ours (s : State) (m : H.Held) := stackA s :: headA s :: (List.range (nodes m).length).map (nodeA s)
abbrev scope (s : State) (m : H.Held) := H.scope (ours s m) (hs s m)
abbrev prem (plan : AccessPlan) (E : Env) (s : State) (own : Own) (h : Hidden H.guard) (m : H.Held) :=
  H.Premises ((), ()) 0 allowed (fun _ _ => 4624) plan E s own h m (hs s m)

structure Facts (E : Env) (s : State) (own : Own) (m : H.Held) : Prop where
  head : BlockGiven ends E s m.blocks.1
  list : ListGiven items E s (nodes m)
  ok : allowed (H.seen s) m
  stack : StackGiven 4624 E s
  apart : ApartAll [] (ours s m)
  away : AwayOr own 4624 s (hs s m) (ours s m)
  heap : HeapGiven own E (hs s m)
  search : hs s m = Handed.Node.searchNow s items 16 (key s) 0 (nodes m).length

variable {plan : AccessPlan} {E : Env} {s : State} {own : Own} {m : H.Held} {i j k : Nat}
theorem areas_eq (s : State) (h : Hidden H.guard) (m : H.Held) :
    H.allAreas 0 s h 4624 m = ours s m := by
  change stackA s :: headA s :: (items.areas s (nodes m).length ++ []) = _
  rw [List.append_nil]
  rfl

theorem enter {h : Hidden H.guard} (p : prem plan E s own h m) : Facts E s own m := by
  obtain ⟨_, _, _, g, ok, st, ap, _, aw, heap, _⟩ := p
  obtain ⟨_, _, _, _, _, bs, _, _, _, _, ts, ls⟩ := g
  have a : ApartAll [] (H.allAreas 0 s h 4624 m ++ []) := ap
  rw [List.append_nil, areas_eq] at a
  have b : AwayOr own 4624 s (hs s m) (H.allAreas 0 s h 4624 m) := aw rfl
  rw [areas_eq] at b
  refine ⟨bs.1, ls.1, ok, st (show 4624 ≠ 0 by decide), a, b, (heap rfl).1, ?_⟩
  exact (Handed.Node.handed_eq H found (m := m) [] found_sound bs ts ls).trans
    (ite_eq_right (show found.equals.address s ≠ 0#64 from ok.1))

theorem fieldPrev (x : Item) : Linked.Field items.node.parts x 0 8 x.prev :=
  .here (j := 0) (by decide)
theorem fieldNext (x : Item) : Linked.Field items.node.parts x 8 8 x.next :=
  .there (.here (j := 0) (by decide))
theorem fieldData (x : Item) : Linked.Field items.node.parts x 16 8 x.data :=
  .there (.there (.here (j := 0) (by decide)))

def Earlier (s : State) (m : H.Held) (i : Nat) :=
  ∀ j (hj : j < (nodes m).length), j < i → (nodes m)[j].data ≠ key s

namespace Facts
variable (f : Facts E s own m)
include f
theorem first : firstOf m = ptr s 0 := by
  have h := number_of_view (((f.head.read (.inr rfl)).2.1).1 0 (by decide))
  exact h.symm.trans (ite_eq_right f.head.some).symm

theorem there (hi : i ≤ (nodes m).length) : ptr s i ≠ 0 ↔ i < (nodes m).length :=
  given_there f.list hi

theorem next (hi : i < (nodes m).length) : (nodes m)[i].next = ptr s (i+1) :=
  (number_of_view ((fieldNext _).view ((f.list.each i hi).read (.inr rfl)).2.1)).symm.trans (given_next f.list hi)

theorem addr (hi : i ≤ (nodes m).length) : at_ m i = ptr s i := by
  cases i with
  | zero => exact f.first
  | succ j =>
    have hj : j < (nodes m).length := hi
    change ((nodes m).map Item.next).getD j 0 = _
    simpa [List.getD, List.getElem?_map, hj] using f.next hj

theorem data (hi : i < (nodes m).length) : Handed.Node.keyAt s items 16 i = (nodes m)[i].data :=
  number_of_view ((fieldData _).view ((f.list.each i hi).read (.inr rfl)).2.1)

theorem hit (hi : i < (nodes m).length) (ear : Earlier s m i) (eq : (nodes m)[i].data = key s) :
    firstWith ((nodes m).map Item.data) (key s) = some i ∧ hs s m = [(ptr s i,24)] := by
  constructor
  · apply List.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨by simpa using hi, ?_, ?_⟩
    · rw [List.getElem_map, beq_iff_eq]; exact eq
    · intro j hj
      rw [List.getElem_map, beq_iff_eq]; exact ear j (Nat.lt_trans hj hi) hj
  · rw [f.search]
    have r := Handed.Node.searchNow_found (s := s) (l := items) (field := 16) (x := key s) (j := 0) hi
      (fun j hj => by rw [Nat.zero_add, f.data (Nat.lt_trans hj hi)]; exact ear j _ hj)
      (by rw [Nat.zero_add, f.data hi, eq])
    rw [Nat.zero_add] at r
    exact r

theorem miss (ear : Earlier s m (nodes m).length) :
    firstWith ((nodes m).map Item.data) (key s) = none ∧ hs s m = [] := by
  constructor
  · apply List.findIdx?_eq_none_iff.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    exact beq_eq_false_iff_ne.mpr (ear j hj hj)
  · rw [f.search]
    exact Handed.Node.searchNow_none fun j hj => by rw [Nat.zero_add, f.data hj]; exact ear j hj hj
end Facts

/-- Identify an area by its index so that ApartAll.store applies even to two areas with the same layout. -/
structure Slot (as_ : List Area) (i : Nat) (a : Area) : Prop where
  lt : i < as_.length
  get : as_[i] = a
  wr : a.written = true
  low : a.start.toNat + a.size ≤ 2^55

theorem Slot.mem {as_ : List Area} {a : Area} (u : Slot as_ i a) : a ∈ as_ :=
  List.mem_iff_getElem.mpr ⟨i,u.lt,u.get⟩

theorem Slot.sep {as_ : List Area} {a b : Area} (u : Slot as_ i a) (v : Slot as_ j b)
    (ap : ApartAll [] as_) (ne : i ≠ j) {o n : Nat} (fit : o+n ≤ a.size) :
    Apart (a.start + BitVec.ofNat 64 o) n b.start b.size := by
  have r := ap.store u.lt v.lt ne (by rw [u.get]; exact u.wr) (by simp)
    (by rw [u.get]; exact u.low) (by rw [v.get]; exact v.low) (off := o) (n := n) (by rw [u.get]; exact fit)
  rwa [u.get, v.get] at r

theorem Slot.disjoint {as_ : List Area} {a b : Area} (u : Slot as_ i a) (v : Slot as_ j b)
    (ap : ApartAll [] as_) (ne : i ≠ j) {q : BitVec 64} (x : Claim.bytes a.start a.size q) :
    ¬ Claim.bytes b.start b.size q := by
  have r := u.sep v ap ne (o := 0) (n := a.size) (by omega)
  rw [BitVec.add_zero] at r
  obtain ⟨d,hd,eq⟩ := x
  rintro ⟨t,ht,e⟩
  have l := r t ht
  rw [← e, eq, BitVec.add_comm a.start, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := u.low; omega)] at l
  omega

namespace Facts
variable (f : Facts E s own m)
include f
theorem headSlot : Slot (ours s m) 1 (headA s) :=
  ⟨by simp [ours],rfl,rfl,f.head.low⟩
theorem nodeSlot (hi : i < (nodes m).length) : Slot (ours s m) (i+2) (nodeA s i) := by
  refine ⟨by simp [ours,hi],?_,rfl,(f.list.each i hi).low⟩
  simp [ours]
theorem stackSlot : Slot (ours s m) 0 (stackA s) := by
  refine ⟨by simp [ours],rfl,rfl,?_⟩
  change (s.regs.SP_EL0 - BitVec.ofNat 64 4624).toNat + 4624 ≤ 2^55
  rw [BitVec.toNat_sub_of_le (by exact f.stack.room)]
  have := f.stack.room
  have := f.stack.low
  change s.regs.SP_EL0.toNat - 4624 + 4624 ≤ 2^55
  omega

theorem far {a : Area} (u : Slot (ours s m) i a) (hk : k < (nodes m).length)
    (e : hs s m = [(ptr s k,24)]) (ne : i ≠ k+2) {q : BitVec 64} (x : Claim.bytes a.start a.size q) :
    ¬ own.whole q := by
  rcases f.away.split (q := q) ⟨a,u.mem,x⟩ with h | ⟨b,hb,h⟩
  · exact h
  rw [e] at hb
  cases List.mem_singleton.mp hb
  exact False.elim (u.disjoint (f.nodeSlot hk) f.apart ne x h)

omit f in
theorem exactArea (e : hs s m = [(ptr s k,24)]) :
    ∀ q, InBlocks (hs s m) q ↔ Claim.bytes (nodeA s k).start (nodeA s k).size q := by
  rw [e]
  intro q
  simp only [InBlocks,List.mem_singleton,exists_eq_left]
  exact Iff.rfl
end Facts
