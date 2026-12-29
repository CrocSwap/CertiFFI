/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Works

/-! Definitions only.
LISTS: structs of one layout, each one linked to the next by a pointer, up to a pointer that is 0. `Chain`, its nodes and `Points` are those of `Chained` in Works.lean; new is only that a claim may have several of them beside everything else, and a header check, which `Chained` lacks.
Node `i` is a `Block`. How many there are is fixed by the memory at the call.

NOT SAID, beside what `Works` leaves open:
* a list that runs in a circle: it has no end, so no call with it meets the premises;
* two lists that share nodes, if one of them is written; lists that are only read may share them;
* what list there is AFTERWARDS: the claim speaks of the nodes that were there at the call, at their old addresses. A changed link is a changed number in its field. New nodes or freed ones: not here;
* trees: a node has ONE link that is followed. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- One list. `node`: layout and use of a node; its `place` is that of the first node. -/
structure ListArg where (chain : Chain) (node : Block)
/-- Node `i`. -/
def ListArg.at (l : ListArg) (i : Nat) : Block := l.chain.node l.node i
/-- What must hold at the call: exactly so many links, then a 0, and each node is there. -/
structure ListGiven (l : ListArg) (E : Env) (s : State) (ns : List (Contents l.node.parts)) : Prop where
  ends : l.chain.Ends s ns.length
  each : ∀ i (h : i < ns.length), BlockGiven (l.at i) E s ns[i]
/-- One area for each node. How many there are depends on the call, so they stand at the very end of the list of areas. -/
def ListArg.areas (l : ListArg) (s : State) (n : Nat) : List Area := (List.range n).map fun i => ⟨l.node.use.writes, (l.at i).base s, l.node.size⟩
/-- Afterwards: as many nodes as before, at the same places, and each holds what the model gives. -/
def ListAfter (l : ListArg) (s : State) (V : Bytes) (n : Nat) (ys : List (Contents l.node.parts)) : Prop :=
  ys.length = n ∧ ∀ i (h : i < ys.length), WrittenBlock s (l.at i) V ys[i]

/-! ## Several of them, for the claim -/
def ListRows : List ListArg → Type | [] => Unit | l :: ls => List (Contents l.node.parts) × ListRows ls
def ListResults : List ListArg → Type | [] => Unit | l :: ls => Back l.node.use false (List (Contents l.node.parts)) × ListResults ls
def AllLists (E : Env) (s : State) : (ls : List ListArg) → ListRows ls → Prop
  | [], _ => True
  | l :: ls, x => ListGiven l E s x.1 ∧ AllLists E s ls x.2
def listAreas (s : State) : (ls : List ListArg) → ListRows ls → List Area
  | [], _ => []
  | l :: ls, x => l.areas s x.1.length ++ listAreas s ls x.2
def AllListsAfter (s : State) (V : Bytes) : (ls : List ListArg) → ListRows ls → ListResults ls → Prop
  | [], _, _ => True
  | l :: ls, x, y => (match Back.option l.node.use false y.1 with | some z => ListAfter l s V x.1.length z | none => True) ∧ AllListsAfter s V ls x.2 y.2
/-- `r` is the address of node `p` of list number `k`, or 0 for `none`. -/
def PointsIn (s : State) : (ls : List ListArg) → ListRows ls → (k : Nat) → (r : BitVec 64) → Option Nat → Prop
  | [], _, _, _, _ => False
  | l :: _, x, 0, r, p => Points l.chain l.node s x.1.length r p
  | _ :: ls, x, k + 1, r, p => PointsIn s ls x.2 k r p
/-- Results that are nodes: a register and the number of the list; the model gives the position in it, or `none` for NULL. -/
def AllPoint (s : State) (ls : List ListArg) (x : ListRows ls) (g : Vector (BitVec 64) 31) : List (Nat × Nat) → List (Option Nat) → Prop
  | [], ps => ps = []
  | n :: ns, p :: ps => PointsIn s ls x n.2 (reg 64 g n.1) p ∧ AllPoint s ls x g ns ps
  | _ :: _, [] => False
/-- In the example call each list has at least two nodes. -/
def LongLists : (ls : List ListArg) → ListRows ls → Prop | [], _ => True | _ :: ls, x => 2 ≤ x.1.length ∧ LongLists ls x.2

/-! ## Header check -/
/-- One list. A node is read or updated, no `or null`, no `loose` (else the function could destroy the link unseen). The link lies inside the node, at a multiple of 8. No range limits its value: with one that leaves out 0 no list would end, and the claim would be empty. The first pointer stands in x0 to x7, or in a declared field of a struct that is read. -/
def ListArg.fine (blocks : List Block) (l : ListArg) : Bool :=
  l.node.place == (l.at 0).place && l.node.sound (l.node :: blocks) && l.node.use.reads && !l.node.null && !l.node.loose && !l.node.parts.isEmpty &&
    (l.chain.back + l.chain.link) % 8 == 0 && decide (8 ≤ l.node.align) && decide (l.chain.back + l.chain.link + 8 ≤ l.node.size) &&
    (l.node.parts.all fun p => p.valid.isEmpty || decide (p.offset + p.size * p.count ≤ l.chain.back + l.chain.link) || decide (l.chain.back + l.chain.link + 8 ≤ p.offset)) &&
    match l.chain.start with | .reg r => decide (r < 8) | .stored _ _ => true | _ => false
/-- All of them beside the rest of the header. Stricter than needed: a list shares its root with nothing else. `others`: pointers that the header names elsewhere. -/
def listsSound (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (others : List Place) (ls : List ListArg) : Bool :=
  ls.all (ListArg.fine blocks) && pairwise (fun a b => a.chain.start.split.1 != b.chain.start.split.1) ls &&
    (ls.all fun l => (match l.chain.start.direct with | some r => (registerRows blocks arrays inputs).all fun w => w.1 != r | none => true) &&
      blocks.all (fun b => b.place.split.1 != l.chain.start.split.1) && arrays.all (fun a => a.place.split.1 != l.chain.start.split.1) && others.all fun p => p.split.1 != l.chain.start.split.1)
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
