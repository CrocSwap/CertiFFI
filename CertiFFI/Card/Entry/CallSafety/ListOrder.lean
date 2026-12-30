/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
import CertiFFI.Card.Entry.CallSafety.ListWords
/-! "The list is in order at the call", as a condition that takes only numbers and places, so that `check` can compare it with the header.
`InOrder` (ListWords.lean) takes functions that the author writes. Here the author names the number of the list in the header, the offset of the pointer back, and the place of the pointer to the last node; everything else comes from the header.
`holds_eq`: the condition says the same as `InOrder` read from memory at the call. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint.ListOrder
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- `list`: the number of the list in the header. `back`: where in a node the pointer to the node before it stands. `last`: where the pointer to the last node stands. -/
structure Order where (list back : Nat) (last : Place)  deriving DecidableEq

/-! ## In the described contents -/
/-- The pointer at byte `o` of node `i`; 0 behind the last. -/
def pointerOf {ps : List Part} (o : Nat) (ns : List (Contents ps)) (i : Nat) : BitVec 64 := ((ns[i]?).bind (fieldIn o ps)).getD 0
/-- Each node points back to the one before it, the first to 0, and `last` is the address of the last node; for an empty list both pointers are 0. -/
def ordered (link back : Nat) (first last : BitVec 64) {ps : List Part} (ns : List (Contents ps)) : Prop :=
  InOrder (nodeAt first (ns.map fun c => (fieldIn link ps c).getD 0)) (pointerOf link ns) (pointerOf back ns) first last ns.length
def inList (at_ : Place → BitVec 64) (back : Nat) (last : Place) : (ls : List ListArg) → ListRows ls → Nat → Prop
  | [], _, _ => False
  | l :: _, ns, 0 => ordered l.chain.link back (at_ l.chain.start) (at_ last) ns.1
  | _ :: ls, ns, k + 1 => inList at_ back last ls ns.2 k
/-- **FOR `allowed`:** this list is in order at the call. -/
def holds (H : Header) (k : Order) : H.Seen → H.Held → Prop := fun x m => inList (Handed.Node.numberAt H x.x m) k.back k.last H.lists m.lists k.list

/-! ## In memory, at the call -/
def orderedNow (s : State) (l : ListArg) (back : Nat) (last : Place) (n : Nat) : Prop :=
  InOrder (fun i => (l.chain.place i).address s) (fun i => number (memory s) ((l.chain.place i).address s + BitVec.ofNat 64 l.chain.link) 8)
    (fun i => number (memory s) ((l.chain.place i).address s + BitVec.ofNat 64 back) 8) (l.chain.start.address s) (last.address s) n
def inListNow (s : State) (back : Nat) (last : Place) : (ls : List ListArg) → ListRows ls → Nat → Prop
  | [], _, _ => False
  | l :: _, ns, 0 => orderedNow s l back last ns.1.length
  | _ :: ls, ns, k + 1 => inListNow s back last ls ns.2 k
/-- From `m` only how many nodes there are. -/
def now (H : Header) (k : Order) (s : State) (m : H.Held) : Prop := inListNow s k.back k.last H.lists m.lists k.list

/-- What the kernel computes from the header: both pointers are declared fields of 8 bytes and not the same one; the first pointer of the list and the pointer to the last node are arguments or declared fields, and not the same place: else the condition would hold only for lists of at most one node. -/
def sound (H : Header) (k : Order) : Bool := handedSound H.blocks [(k.last, 1)] && (match H.lists[k.list]? with | some l => Handed.Node.fits H.blocks k.back l | none => false) && H.lists[k.list]?.all fun l => l.chain.start != k.last

/-! ## Both mean the same -/
theorem stands_same {a a' n n' p p' : Nat → BitVec 64} : ∀ {ks : List Nat} {f b : BitVec 64}, Stands a n p f b ks → (∀ j ∈ ks, a' j = a j ∧ n' j = n j ∧ p' j = p j) → Stands a' n' p' f b ks
  | [], _, _, h, _ => h
  | k :: ks, _, _, ⟨x, y, z, more⟩, e => by
    obtain ⟨u, v, w⟩ := e k List.mem_cons_self
    refine ⟨x, y.trans u.symm, w.trans z, ?_⟩
    rw [v, u]
    exact stands_same more fun j m => e j (List.mem_cons_of_mem _ m)
theorem last_same {a a' : Nat → BitVec 64} {ks : List Nat} (e : ∀ j ∈ ks, a' j = a j) : lastOf a' ks = lastOf a ks := by
  unfold lastOf
  cases h : ks.getLast? with
  | none => rfl
  | some k => exact congrArg (fun x => (some x).getD 0) (e k (List.mem_of_getLast? h))
theorem order_same {a a' n n' p p' : Nat → BitVec 64} {f l : BitVec 64} {k : Nat} (e : ∀ j < k, a' j = a j ∧ n' j = n j ∧ p' j = p j) : InOrder a n p f l k ↔ InOrder a' n' p' f l k := by
  have e' : ∀ j ∈ List.range k, a' j = a j ∧ n' j = n j ∧ p' j = p j := fun j m => e j (List.mem_range.mp m)
  constructor
  · rintro ⟨x, y⟩
    exact ⟨stands_same x e', y.trans (last_same fun j m => (e' j m).1).symm⟩
  · rintro ⟨x, y⟩
    exact ⟨stands_same x fun j m => ⟨(e' j m).1.symm, (e' j m).2.1.symm, (e' j m).2.2.symm⟩, y.trans (last_same fun j m => (e' j m).1)⟩

theorem ordered_eq {E : Env} {s : State} {l : ListArg} {back : Nat} {last : Place} {ns : List (Contents l.node.parts)} (zero : l.chain.back = 0) (use : l.node.use = .read ∨ l.node.use = .update)
    (link : l.node.parts.any (Part.isPointer l.chain.link) = true) (has : l.node.parts.any (Part.isPointer back) = true) (given : ListGiven l E s ns) :
    ordered l.chain.link back (l.chain.start.address s) (last.address s) ns ↔ orderedNow s l back last ns.length := by
  have field (o : Nat) (ok : l.node.parts.any (Part.isPointer o) = true) (i : Nat) (h : i < ns.length) : fieldIn o l.node.parts ns[i] = some (number (memory s) ((l.chain.place i).address s + BitVec.ofNat 64 o) 8) := by
    have base : (l.at i).base s = (l.chain.place i).address s := by simp [ListArg.at, Chain.node, Block.base, zero]
    have holds : Memory.Holds (memory s) ((l.chain.place i).address s) l.node.parts ns[i] := base ▸ ((given.each i h).read use).2.1
    exact fieldIn_number holds ok
  refine order_same fun i h => ⟨?_, ?_, ?_⟩
  · refine (nodeAt_eq l.chain s ns.length given.ends _ (List.length_map ..) ?_ i h).symm
    intro j a
    have b : j < ns.length := by simpa using a
    rw [List.getElem_map, field _ link j b]; rfl
  · simp only [pointerOf, List.getElem?_eq_getElem h, Option.bind_some, field _ link i h]; rfl
  · simp only [pointerOf, List.getElem?_eq_getElem h, Option.bind_some, field _ has i h]; rfl
theorem inList_eq {E : Env} {s : State} {blocks : List Block} {at_ : Place → BitVec 64} {back : Nat} {last : Place} (right : ∀ p, handedSound blocks [(p, 1)] = true → at_ p = p.address s) (lastOk : handedSound blocks [(last, 1)] = true) :
    ∀ (ls : List ListArg) (ns : ListRows ls) (k : Nat), AllLists E s ls ns → (match ls[k]? with | some l => Handed.Node.fits blocks back l | none => false) = true → (inList at_ back last ls ns k ↔ inListNow s back last ls ns k)
  | [], _, _, _, h => by cases h
  | l :: _, ns, 0, all, h => by
    simp only [List.getElem?_cons_zero, Handed.Node.fits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨zero, use⟩, link⟩, has⟩, -⟩, start⟩ := h
    show ordered l.chain.link back (at_ l.chain.start) (at_ last) ns.1 ↔ _
    rw [right _ start, right _ lastOk]
    exact ordered_eq zero use link has all.1
  | _ :: ls, ns, k + 1, all, h => inList_eq right lastOk ls ns.2 k all.2 (by simpa using h)
/-- **What `check` prints is what the claim says:** the condition holds exactly if the list in memory is in order at the call. -/
theorem holds_eq (H : Header) (k : Order) {E : Env} {s : State} {m : H.Held} (replies : List Reply) (ok : sound H k = true) (blocks : All E s H.blocks m.blocks) (lists : AllLists E s H.lists m.lists) :
    holds H k (H.seen s replies) m ↔ now H k s m := by
  simp only [sound, Bool.and_eq_true] at ok
  exact inList_eq (fun p h => Handed.Node.numberAt_eq H h blocks replies) ok.1.1 H.lists m.lists k.list lists ok.1.2
end CertiFFI.Card.Entry.CallSafety.Claim.Joint.ListOrder
end
#print axioms CertiFFI.Card.Entry.CallSafety.Claim.Joint.ListOrder.holds_eq
