/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHanded
/-! # Blocks that the caller hands over: one list with several kinds of entries
`handedFrom H [entry, ...]`. `.at_ place size` is an entry of `handedAt`. `.computed from` is a block with a computed start.
Some blocks do not begin where a stored pointer leads, but a number of bytes BEFORE it, and their size depends on a field: a table can keep the pointer to its array behind the values, and in front of its hash nodes there may be 8 more bytes.
A `From` says the start and the size with sums: a fixed number, a fixed number times a count, and fixed numbers that count only under a condition. No block if the pointer is NULL, if a struct that is named isn't there, or if a condition in `only` isn't met.
All numbers are natural numbers. If more is taken off than the pointer holds, the start counts as 0, and the claim asks that no block handed over is at 0 (`HeapGiven`): such a call is outside the claim, nothing wraps around.
`handedFrom_eq` says that the text and the definition mean the same: the numbers are those that stand in memory at the call. With `.at_` alone the list is `handedAt` (`handedFrom_at`). -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-! `Handed`: a namespace of its own, for `Amount`, `Count` and `Field` are names in Claim.Memory already, and many files open both. -/
namespace Handed
/-! ## The form -/
/-- An unsigned number of `size` bytes at byte `offset` of a struct that the header describes. -/
structure Field where (struct : Place) (offset size : Nat)
  deriving DecidableEq
/-- Bit `bit` of the number is clear; the number is larger than `c`. -/
inductive When | clear (f : Field) (bit : Nat) | above (f : Field) (c : Nat)
/-- The number itself, or 2 to its power. -/
inductive Count | field (f : Field) | twoTo (f : Field)
/-- `fixed`, and `k * count` for `each = some (k, count)`, and each number in `more` whose condition is met. -/
structure Amount where
  fixed : Nat := 0
  each : Option (Nat × Count) := none
  more : List (When × Nat) := []
/-- One block: it begins `before` bytes before the pointer at `pointer`, and has at least `size` bytes. It is handed over only if every condition in `only` is met. -/
structure From where
  pointer : Place
  before : Amount := {}
  size : Amount
  only : List When := []

/-! ## What it means, for any way `n` to read a field. `none`: the struct isn't there -/
def When.met (n : Field → Option Nat) : When → Option Bool
  | .clear f b => (n f).map fun v => !v.testBit b
  | .above f c => (n f).map fun v => decide (c < v)
def Count.of (n : Field → Option Nat) : Count → Option Nat | .field f => n f | .twoTo f => (n f).map (2 ^ ·)
def moreOf (n : Field → Option Nat) : List (When × Nat) → Option Nat
  | [] => some 0
  | (w, k) :: rest => (w.met n).bind fun b => (moreOf n rest).map ((if b then k else 0) + ·)
def eachOf (n : Field → Option Nat) : Option (Nat × Count) → Option Nat | none => some 0 | some (k, c) => (c.of n).map (k * ·)
def Amount.of (n : Field → Option Nat) (a : Amount) : Option Nat := (eachOf n a.each).bind fun e => (moreOf n a.more).map (a.fixed + e + ·)
/-- `p - k` as natural numbers, and 0 if `k` is larger than `p`. -/
def startOf (p : BitVec 64) (k : Nat) : BitVec 64 := if k ≤ p.toNat then p - BitVec.ofNat 64 k else 0#64
def From.block (n : Field → Option Nat) (x : From) : Option (BitVec 64) → List (BitVec 64 × Nat)
  | none => []
  | some p => if p = 0#64 then [] else if x.only.all (fun w => w.met n == some true) then match x.before.of n, x.size.of n with | some k, some z => [(startOf p k, z)] | _, _ => [] else []

/-! ## Reading a field out of the described contents -/
def Part.isNumber (o size : Nat) (p : Part) : Bool := p.offset == o && p.size == size && p.count == 1
def numberIn (o size : Nat) : (ps : List Part) → Contents ps → Option Nat
  | [], _ => none
  | p :: ps, x => if h : Part.isNumber o size p = true then some (x.1[0]'(by simp only [Part.isNumber, Bool.and_eq_true, beq_iff_eq] at h; omega)).toNat else numberIn o size ps x.2
def Block.holds (f : Field) (b : Block) : Bool := b.place == f.struct && (b.use == .read || b.use == .update) && b.parts.any (Part.isNumber f.offset f.size)
def numberOf : (bs : List Block) → Ins bs → Field → Option Nat
  | [], _, _ => none
  | b :: bs, x, f => if Block.holds f b = true then (OrNull.option b.null x.1).bind (numberIn f.offset f.size b.parts) else numberOf bs x.2 f
/-- What one entry hands over at a call: one block or none. -/
def From.handed (H : Header) (x : From) : H.Seen → H.Held → List (BitVec 64 × Nat) := fun y m => x.block (numberOf H.blocks m.blocks) (pointerIn H.blocks y.x m.blocks x.pointer)

/-! ## What `check` asks the kernel for -/
def When.fields : When → List Field | .clear f _ | .above f _ => [f]
def Count.fields : Count → List Field | .field f | .twoTo f => [f]
def Amount.fields (a : Amount) : List Field := (match a.each with | none => [] | some (_, c) => c.fields) ++ a.more.flatMap (·.1.fields)
def From.fields (x : From) : List Field := x.before.fields ++ x.size.fields ++ x.only.flatMap (·.fields)
def When.sound : When → Bool | .clear f b => decide (b < 8 * f.size) | .above .. => true
def Amount.sound (a : Amount) : Bool := (match a.each with | some (_, .twoTo f) => f.size == 1 | _ => true) && a.more.all (·.1.sound)
/-- The pointer stands at a place as `handedAt` allows; each number is one field of 1, 2, 4 or 8 bytes of a struct that the header describes and the function reads; each bit lies in its field; `twoTo` only of one byte. That no place stands twice in the list is asked of the list. -/
def From.sound (blocks : List Block) (x : From) : Bool :=
  handedSound blocks [(x.pointer, 0)] && (x.fields.all fun f => [1, 2, 4, 8].contains f.size && blocks.any (Block.holds f)) && x.before.sound && x.size.sound && x.only.all When.sound

/-! ## The start as a natural number -/
theorem startOf_natural (p : BitVec 64) (k : Nat) : startOf p k = 0#64 ∨ (startOf p k).toNat + k = p.toNat := by
  unfold startOf
  split
  · rename_i h
    right
    have := p.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact .inl rfl
theorem startOf_zero (p : BitVec 64) : startOf p 0 = p := by simp [startOf]

/-! ## The form and the memory -/
/-- What stands in memory at a field; `none` if the struct isn't there. -/
def Field.now (s : State) (f : Field) : Option Nat :=
  if f.struct.address s = 0#64 then none else some (number (memory s) (f.struct.address s + BitVec.ofNat 64 f.offset) f.size).toNat
theorem numberIn_memory {V : Bytes} {base : BitVec 64} {o size : Nat} : ∀ {ps : List Part} {x : Contents ps}, Memory.Holds V base ps x → ps.any (Part.isNumber o size) = true →
    numberIn o size ps x = some (number V (base + BitVec.ofNat 64 o) size).toNat
  | [], _, _, h => by cases h
  | p :: ps, x, holds, h => by
    unfold numberIn
    by_cases is : Part.isNumber o size p = true
    · rw [dite_eq_left is]
      obtain ⟨offset, size', count, valid⟩ := p
      simp only [Part.isNumber, Bool.and_eq_true, beq_iff_eq] at is
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := is
      have here := number_of_view (holds.1 0 Nat.one_pos)
      simp only [Nat.mul_zero, Nat.add_zero] at here
      rw [here]
    · rw [dite_eq_right is]
      rw [List.any_cons, Bool.or_eq_true] at h
      exact numberIn_memory holds.2 (h.resolve_left is)
theorem numberOf_memory {E : Env} {s : State} {f : Field} : ∀ {bs : List Block} {x : Ins bs}, All E s bs x → bs.any (Block.holds f) = true → numberOf bs x f = f.now s
  | [], _, _, h => by cases h
  | b :: bs, x, all, h => by
    unfold numberOf
    by_cases is : Block.holds f b = true
    · rw [ite_eq_left is]
      obtain ⟨struct, o, size⟩ := f
      simp only [Block.holds, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at is
      obtain ⟨⟨rfl, use⟩, has⟩ := is
      have here := all.1
      cases e : OrNull.option b.null x.1 with
      | none =>
        rw [e] at here
        exact (ite_eq_left (Place.absent_zero s _ here)).symm
      | some y =>
        rw [e] at here
        exact (numberIn_memory (here.read use).2.1 has).trans (ite_eq_right here.some).symm
    · rw [ite_eq_right is]
      rw [List.any_cons, Bool.or_eq_true] at h
      exact numberOf_memory all.2 (h.resolve_left is)

/-! Two ways to read that agree on the named fields give the same block. -/
section Same
variable {n k : Field → Option Nat}
theorem When.met_same (w : When) (same : ∀ f ∈ w.fields, n f = k f) : w.met n = w.met k := by
  cases w <;> simp only [When.met, same _ (List.mem_singleton_self _)]
theorem Count.of_same (c : Count) (same : ∀ f ∈ c.fields, n f = k f) : c.of n = c.of k := by
  cases c <;> simp only [Count.of, same _ (List.mem_singleton_self _)]
theorem moreOf_same : ∀ (l : List (When × Nat)), (∀ f ∈ l.flatMap (·.1.fields), n f = k f) → moreOf n l = moreOf k l
  | [], _ => rfl
  | (w, z) :: rest, same => by
    have first := w.met_same fun f mem => same f (List.mem_flatMap.mpr ⟨_, List.mem_cons_self, mem⟩)
    have others := moreOf_same rest fun f mem => by
      obtain ⟨a, ma, mf⟩ := List.mem_flatMap.mp mem
      exact same f (List.mem_flatMap.mpr ⟨a, List.mem_cons_of_mem _ ma, mf⟩)
    simp only [moreOf, first, others]
theorem Amount.of_same (a : Amount) (same : ∀ f ∈ a.fields, n f = k f) : a.of n = a.of k := by
  have each : eachOf n a.each = eachOf k a.each := by
    cases e : a.each with
    | none => rfl
    | some c => simp only [eachOf, c.2.of_same fun f mem => same f (List.mem_append_left _ (by rw [e]; exact mem))]
  unfold Amount.of
  rw [each, moreOf_same a.more fun f mem => same f (List.mem_append_right _ mem)]
theorem From.block_same (x : From) (same : ∀ f ∈ x.fields, n f = k f) (p : Option (BitVec 64)) : x.block n p = x.block k p := by
  have before := x.before.of_same fun f mem => same f (List.mem_append_left _ (List.mem_append_left _ mem))
  have size := x.size.of_same fun f mem => same f (List.mem_append_left _ (List.mem_append_right _ mem))
  have only : ∀ w ∈ x.only, w.met n = w.met k := fun w mw => w.met_same fun f mem => same f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, mw, mem⟩))
  have all : x.only.all (fun w => w.met n == some true) = x.only.all (fun w => w.met k == some true) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall_congr' fun w => forall_congr' fun mw => by rw [only w mw]
  cases p with
  | none => rfl
  | some p => simp only [From.block, before, size, all]
end Same

/-- The pointer that stands at a place of the form; NULL if a struct on the way isn't there. For the blocks this makes no difference. -/
theorem From.block_pointer {H : Header} {E : Env} {s : State} {m : H.Held} (all : All E s H.blocks m.blocks) (n : Field → Option Nat) (x : From) (ok : handedSound H.blocks [(x.pointer, 0)] = true) :
    x.block n (pointerIn H.blocks (argsOf s) m.blocks x.pointer) = x.block n (some (x.pointer.address s)) := by
  have one := handedAt_eq H ok all []
  simp only [handedAt, List.flatMap_cons, List.flatMap_nil, List.append_nil] at one
  change blockAt 0 (pointerIn H.blocks (argsOf s) m.blocks x.pointer) = _ at one
  cases e : pointerIn H.blocks (argsOf s) m.blocks x.pointer with
  | none =>
    rw [e] at one
    by_cases zero : x.pointer.address s = 0#64
    · simp [From.block, zero]
    · simp [blockAt, zero] at one
  | some a =>
    rw [e] at one
    by_cases za : a = 0#64 <;> by_cases zero : x.pointer.address s = 0#64 <;> simp_all [blockAt, From.block]
/-- **What `check` prints is what the claim says.** At a call with the described memory every number is the one that stands in memory at its field, and the pointer the one at its place. -/
theorem From.handed_eq (H : Header) {x : From} (sound : x.sound H.blocks = true) {E : Env} {s : State} {m : H.Held} (all : All E s H.blocks m.blocks) (replies : List Reply) :
    x.handed H (H.seen s replies) m = x.block (Field.now s) (some (x.pointer.address s)) := by
  simp only [From.sound, Bool.and_eq_true] at sound
  refine (x.block_same (fun f mf => ?_) _).trans (From.block_pointer all (Field.now s) x sound.1.1.1.1)
  have one := List.all_eq_true.mp sound.1.1.1.2 f mf
  rw [Bool.and_eq_true] at one
  exact numberOf_memory all one.2
/-- Without computed parts it is an entry of `handedAt`. -/
theorem From.handed_at (H : Header) (p : Place) (n : Nat) (y : H.Seen) (m : H.Held) : From.handed H { pointer := p, size := { fixed := n } } y m = blockAt n (pointerIn H.blocks y.x m.blocks p) := by
  unfold From.handed
  cases pointerIn H.blocks y.x m.blocks p with
  | none => rfl
  | some a => simp [From.block, blockAt, Amount.of, eachOf, moreOf, startOf_zero]

/-! # Blocks named by an array of structs
`Whole`: an array of the header's structs is itself a block, as large as all its structs together.
`Each`: in EACH struct of such an array, the pointer at byte `offset` names a block. Its size is not said, so the function may not read or write it. NULL names no block. -/
/-- How many structs array `i` has at the call. -/
def countIn : (ts : List StructArray) → StructRows ts → Nat → Nat
  | [], _, _ => 0
  | _ :: _, x, 0 => x.1.length
  | _ :: ts, x, i + 1 => countIn ts x.2 i
/-- The pointers at byte `o` of the structs of array `i`, in order. -/
def pointersIn (o : Nat) : (ts : List StructArray) → StructRows ts → Nat → List (BitVec 64)
  | [], _, _ => []
  | t :: _, x, 0 => x.1.filterMap fun r => fieldIn o t.first.parts r.fields
  | _ :: ts, x, i + 1 => pointersIn o ts x.2 i
theorem pointerIn_block {E : Env} {s : State} {blocks : List Block} {x : Ins blocks} (all : All E s blocks x) {p : Place} (ok : handedSound blocks [(p, 0)] = true) (n : Nat) :
    blockAt n (pointerIn blocks (argsOf s) x p) = blockAt n (some (p.address s)) := by
  have this := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).1 _ (List.mem_singleton_self _)
  cases p with
  | reg r => exact congrArg (blockAt n) (dite_eq_left (of_decide_eq_true this))
  | stored base o => exact fieldOf_address all (Bool.and_eq_true _ _ |>.mp this).2 n
  | start _ | thread _ | belowSP _ | before _ _ | after _ _ | plus _ _ _ _ => cases this

theorem filterMap_range {α β : Type} (f : α → Option β) : ∀ (l : List α) (g : Nat → β), (∀ k (h : k < l.length), f l[k] = some (g k)) → l.filterMap f = (List.range l.length).map g
  | [], _, _ => rfl
  | a :: l, g, each => by
    have head : f a = some (g 0) := each 0 (Nat.succ_pos _)
    have tail := filterMap_range f l (fun k => g (k + 1)) fun k h => each (k + 1) (Nat.succ_lt_succ h)
    rw [List.filterMap_cons_some head, tail, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- The number of structs is the one that the header asks for: a number in a register or a field, or up to an address. -/
theorem countIn_counted {E : Env} {s : State} : ∀ {ts : List StructArray} {x : StructRows ts} {i : Nat} {t : StructArray}, AllStructs E s ts x → ts[i]? = some t → t.Counted s (countIn ts x i)
  | [], _, _, _, _, h => by cases h
  | _ :: _, _, 0, _, all, h => by cases h; exact all.1.count
  | _ :: ts, _, i + 1, _, all, h => countIn_counted (ts := ts) (i := i) all.2 h

theorem pointersIn_memory {E : Env} {s : State} {o : Nat} : ∀ {ts : List StructArray} {x : StructRows ts} {i : Nat} {t : StructArray}, AllStructs E s ts x → ts[i]? = some t →
    t.first.use.reads = true → t.first.parts.any (Part.isPointer o) = true →
    pointersIn o ts x i = (List.range (countIn ts x i)).map fun k => number (memory s) ((t.at k).base s + BitVec.ofNat 64 o) 8
  | [], _, _, _, _, h, _, _ => by cases h
  | t :: _, x, 0, _, all, h, reads, has => by
    cases h
    refine filterMap_range _ x.1 _ fun k lt => ?_
    have use : t.first.use = .read ∨ t.first.use = .update := by simpa only [Use.reads, Bool.or_eq_true, beq_iff_eq] using reads
    exact fieldIn_number ((all.1.each k lt).read use).2.1 has
  | _ :: ts, _, i + 1, _, all, h, reads, has => pointersIn_memory (ts := ts) (i := i) all.2 h reads has

/-! ## Kind: the array as one block -/
/-- `array`: which entry of the header's `structs`. -/
structure Whole where (array : Nat)
  deriving DecidableEq
def Whole.handed (H : Header) (k : Whole) : H.Seen → H.Held → List (BitVec 64 × Nat) := fun y m => match H.structs[k.array]? with
  | none => []
  | some t => blockAt (t.first.size * countIn H.structs m.structs k.array) (pointerIn H.blocks y.x m.blocks t.first.place)
/-- Not with `until`: the end entry that is read there would lie outside the block. -/
def Whole.sound (H : Header) (k : Whole) : Bool := match H.structs[k.array]? with
  | none => false
  | some t => handedSound H.blocks [(t.first.place, 0)] && (match t.count with | .until _ _ _ => false | _ => true)
/-- From memory. Only the number of structs comes from the contents; `countIn_counted` says that it is the one that the header asks for. -/
def Whole.now (H : Header) (k : Whole) (s : State) (m : H.Held) : List (BitVec 64 × Nat) := match H.structs[k.array]? with
  | none => []
  | some t => if t.first.place.address s = 0#64 then [] else [(t.first.place.address s, t.first.size * countIn H.structs m.structs k.array)]
theorem Whole.handed_eq (H : Header) {k : Whole} (sound : k.sound H = true) {E : Env} {s : State} {m : H.Held} (all : All E s H.blocks m.blocks) (_ : AllStructs E s H.structs m.structs) (_ : AllLists E s H.lists m.lists) (replies : List Reply) :
    k.handed H (H.seen s replies) m = k.now H s m := by
  unfold Whole.sound at sound
  unfold Whole.handed Whole.now
  cases h : H.structs[k.array]? with
  | none => rfl
  | some t =>
    rw [h] at sound
    exact pointerIn_block all (Bool.and_eq_true _ _ |>.mp sound).1 _

/-! ## Kind: a pointer in each struct -/
/-- `array`: which entry of the header's `structs`; `offset`: the byte in each struct where the pointer stands. -/
structure Each where (array offset : Nat)
  deriving DecidableEq
def Each.handed (H : Header) (k : Each) : H.Seen → H.Held → List (BitVec 64 × Nat) := fun _ m => (pointersIn k.offset H.structs m.structs k.array).flatMap fun a => blockAt 0 (some a)
def Each.sound (H : Header) (k : Each) : Bool := match H.structs[k.array]? with
  | none => false
  | some t => t.first.use.reads && t.first.parts.any (Part.isPointer k.offset)
def Each.now (H : Header) (k : Each) (s : State) (m : H.Held) : List (BitVec 64 × Nat) := match H.structs[k.array]? with
  | none => []
  | some t => (List.range (countIn H.structs m.structs k.array)).flatMap fun j =>
      let a := number (memory s) ((t.at j).base s + BitVec.ofNat 64 k.offset) 8
      if a = 0#64 then [] else [(a, 0)]
theorem Each.handed_eq (H : Header) {k : Each} (sound : k.sound H = true) {E : Env} {s : State} {m : H.Held} (_ : All E s H.blocks m.blocks) (structs : AllStructs E s H.structs m.structs) (_ : AllLists E s H.lists m.lists) (replies : List Reply) :
    k.handed H (H.seen s replies) m = k.now H s m := by
  unfold Each.sound at sound
  unfold Each.handed Each.now
  cases h : H.structs[k.array]? with
  | none => rw [h] at sound; cases sound
  | some t =>
    rw [h] at sound
    have ok := Bool.and_eq_true _ _ |>.mp sound
    show (pointersIn k.offset H.structs m.structs k.array).flatMap _ = _
    rw [pointersIn_memory structs h ok.1 ok.2, List.flatMap_map]
    rfl

/-! ## Kind: a node of a list, found by a search
The block is the FIRST node of a list whose field at byte `field` holds the number that stands at the place `equals`. If no node fits, or if that number is 0, there is no block. -/
namespace Node
/-- `list`: the number of the list in the header. -/
structure Found where (list field : Nat) (equals : Place)  deriving DecidableEq

/-! ## In the described contents -/
/-- `p`: where the first of these nodes stands. The next one stands where the link of this one points. -/
def search (link field size : Nat) (x : BitVec 64) {ps : List Part} : BitVec 64 → List (Contents ps) → List (BitVec 64 × Nat)
  | _, [] => []
  | p, c :: more => if fieldIn field ps c = some x then [(p, size)] else search link field size x ((fieldIn link ps c).getD 0) more
/-- The number at a place, 0 if the struct isn't there. -/
def numberAt (H : Header) (args : Args) (m : H.Held) (p : Place) : BitVec 64 := (pointerIn H.blocks args m.blocks p).getD 0
def inList (at_ : Place → BitVec 64) (field : Nat) (x : BitVec 64) : (ls : List ListArg) → ListRows ls → Nat → List (BitVec 64 × Nat)
  | [], _, _ => []
  | l :: _, ns, 0 => search l.chain.link field l.node.size x (at_ l.chain.start) ns.1
  | _ :: ls, ns, k + 1 => inList at_ field x ls ns.2 k
def handed (H : Header) (k : Found) : H.Seen → H.Held → List (BitVec 64 × Nat) := fun x m =>
  let n := numberAt H x.x m k.equals
  if n = 0#64 then [] else inList (numberAt H x.x m) k.field n H.lists m.lists k.list

/-! ## In memory, at the call -/
/-- Of the `n` nodes from node `j` on, the first whose field holds `x`. -/
def searchNow (s : State) (l : ListArg) (field : Nat) (x : BitVec 64) : (j n : Nat) → List (BitVec 64 × Nat)
  | _, 0 => []
  | j, n + 1 => if number (memory s) ((l.chain.place j).address s + BitVec.ofNat 64 field) 8 = x then [((l.chain.place j).address s, l.node.size)] else searchNow s l field x (j + 1) n
def inListNow (s : State) (field : Nat) (x : BitVec 64) : (ls : List ListArg) → ListRows ls → Nat → List (BitVec 64 × Nat)
  | [], _, _ => []
  | l :: _, ns, 0 => searchNow s l field x 0 ns.1.length
  | _ :: ls, ns, k + 1 => inListNow s field x ls ns.2 k
/-- From `m` only how many nodes there are. -/
def now (H : Header) (k : Found) (s : State) (m : H.Held) : List (BitVec 64 × Nat) :=
  if k.equals.address s = 0#64 then [] else inListNow s k.field (k.equals.address s) H.lists m.lists k.list

/-! ## What the kernel computes from the header -/
/-- Link and field are declared fields of 8 bytes; the node begins at its link target; the list's first pointer is an argument or a declared field. -/
def fits (blocks : List Block) (field : Nat) (l : ListArg) : Bool :=
  l.chain.back == 0 && (l.node.use == .read || l.node.use == .update) && l.node.parts.any (Part.isPointer l.chain.link) && l.node.parts.any (Part.isPointer field) && field != l.chain.link && handedSound blocks [(l.chain.start, 1)]
def sound (H : Header) (k : Found) : Bool := handedSound H.blocks [(k.equals, 1)] && match H.lists[k.list]? with | some l => fits H.blocks k.field l | none => false
/-! KEY for "none stands twice": the whole entry, list, field and place. That two entries of different kinds never name the same block is a premise of the claim (`HeapGiven.once`), as for all kinds. -/

/-! ## Both mean the same -/
theorem getD_of_blockAt {o : Option (BitVec 64)} {a : BitVec 64} (h : blockAt 1 o = blockAt 1 (some a)) : o.getD 0 = a := by
  cases o with
  | none =>
    by_cases z : a = 0#64
    · exact z.symm
    · simp [blockAt, z] at h
  | some b =>
    by_cases z : a = 0#64
    · by_cases y : b = 0#64
      · simp [y, z]
      · simp [blockAt, y, z] at h
    · by_cases y : b = 0#64
      · simp [blockAt, y, z] at h
      · simpa [blockAt, y, z] using h
theorem numberAt_eq (H : Header) {p : Place} (sound : handedSound H.blocks [(p, 1)] = true) {E : Env} {s : State} {m : H.Held} (all : All E s H.blocks m.blocks) (replies : List Reply) :
    numberAt H (H.seen s replies).x m p = p.address s := by
  have h := handedAt_eq H sound all replies
  apply getD_of_blockAt
  simpa [handedAt, blockAt] using h
theorem search_eq {E : Env} {s : State} {l : ListArg} {field : Nat} {x : BitVec 64} (back : l.chain.back = 0) (use : l.node.use = .read ∨ l.node.use = .update) (link : l.node.parts.any (Part.isPointer l.chain.link) = true)
    (has : l.node.parts.any (Part.isPointer field) = true) : ∀ (ns : List (Contents l.node.parts)) (j : Nat), (∀ i (h : i < ns.length), BlockGiven (l.at (j + i)) E s ns[i]) →
    search l.chain.link field l.node.size x ((l.chain.place j).address s) ns = searchNow s l field x j ns.length
  | [], _, _ => rfl
  | c :: more, j, given => by
    have first := given 0 (Nat.succ_pos _)
    have base : (l.at j).base s = (l.chain.place j).address s := by simp [ListArg.at, Chain.node, Block.base, back]
    have there : (l.chain.place j).address s ≠ 0 := base ▸ first.some
    have holds : Memory.Holds (memory s) ((l.chain.place j).address s) l.node.parts c := base ▸ (first.read use).2.1
    have next : (fieldIn l.chain.link l.node.parts c).getD 0 = (l.chain.place (j + 1)).address s := by
      rw [fieldIn_number holds link]; exact (ite_eq_right there).symm
    have rest := search_eq (x := x) back use link has more (j + 1) fun i h => by
      have := given (i + 1) (Nat.succ_lt_succ h)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    show (if fieldIn field l.node.parts c = some x then _ else search l.chain.link field l.node.size x ((fieldIn l.chain.link l.node.parts c).getD 0) more) = _
    rw [next, rest, fieldIn_number holds has]
    simp only [Option.some.injEq]; rfl
theorem inList_eq {E : Env} {s : State} {blocks : List Block} {at_ : Place → BitVec 64} {field : Nat} {x : BitVec 64} (right : ∀ p, handedSound blocks [(p, 1)] = true → at_ p = p.address s) : ∀ (ls : List ListArg) (ns : ListRows ls) (k : Nat),
    AllLists E s ls ns → (match ls[k]? with | some l => fits blocks field l | none => false) = true → inList at_ field x ls ns k = inListNow s field x ls ns k
  | [], _, _, _, h => by cases h
  | l :: _, ns, 0, all, h => by
    simp only [List.getElem?_cons_zero, fits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨back, use⟩, link⟩, has⟩, -⟩, start⟩ := h
    show search l.chain.link field l.node.size x (at_ l.chain.start) ns.1 = _
    rw [right _ start]
    exact search_eq (E := E) back use link has ns.1 0 fun i h => by rw [Nat.zero_add]; exact all.1.each i h
  | _ :: ls, ns, k + 1, all, h => inList_eq right ls ns.2 k all.2 (by simpa using h)
/-- **What `check` prints is what the claim says.** -/
theorem handed_eq (H : Header) (k : Found) {E : Env} {s : State} {m : H.Held} (replies : List Reply) (ok : sound H k = true) (blocks : All E s H.blocks m.blocks) (_ : AllStructs E s H.structs m.structs) (lists : AllLists E s H.lists m.lists) :
    handed H k (H.seen s replies) m = now H k s m := by
  simp only [sound, Bool.and_eq_true] at ok
  unfold handed now
  simp only [numberAt_eq H ok.1 blocks replies]
  by_cases z : k.equals.address s = 0#64
  · rw [ite_eq_left z, ite_eq_left z]
  · rw [ite_eq_right z, ite_eq_right z]
    exact inList_eq (fun p h => numberAt_eq H h blocks replies) H.lists m.lists k.list lists ok.2
end Node

/-- What an entry names, so that nothing is named twice: the pointer at a place, a pointer in each struct of an array, or a node found by a search. -/
inductive Key | place (p : Place) | each (array offset : Nat) | node (k : Node.Found)
  deriving DecidableEq
end Handed

/-! ## The list
Each kind of entry brings the same four things: what it hands over by the contents (`handed`), what the kernel computes from the header (`sound`), the same list read from memory at the call (`now`; from `m` only how many structs or nodes there are), and the theorem that both are the same. A new kind is one constructor and one line in each of these. -/
/-- The kinds of entries. -/
inductive HandedBy | at_ (p : Place) (size : Nat) | computed (x : Handed.From) | array (k : Handed.Whole) | each (k : Handed.Each) | node (k : Handed.Node.Found)
/-- `none` only for an array that the header doesn't have, and that is not sound. -/
def HandedBy.key (H : Header) : HandedBy → Option Handed.Key
  | .at_ p _ => some (.place p) | .computed x => some (.place x.pointer) | .array k => H.structs[k.array]?.map (.place ·.first.place) | .each k => some (.each k.array k.offset) | .node k => some (.node k)
def HandedBy.handed (H : Header) : HandedBy → H.Seen → H.Held → List (BitVec 64 × Nat)
  | .at_ p n => fun y m => blockAt n (pointerIn H.blocks y.x m.blocks p)
  | .computed x => x.handed H | .array k => k.handed H | .each k => k.handed H | .node k => Handed.Node.handed H k
/-- THE FORM that `check` can say in words. -/
def handedFrom (H : Header) (l : List HandedBy) : H.Seen → H.Held → List (BitVec 64 × Nat) := fun y m => l.flatMap fun e => e.handed H y m
def HandedBy.noStart (H : Header) : HandedBy → Bool
  | .at_ p _ => !p.hasStart
  | .computed x => !x.pointer.hasStart && x.fields.all (fun f => !f.struct.hasStart)
  | .array k => H.structs[k.array]?.all structNoStart
  | .each k => H.structs[k.array]?.all structNoStart
  | .node k => !k.equals.hasStart && H.lists[k.list]?.all listNoStart
def HandedBy.sound (H : Header) (e : HandedBy) : Bool :=
  e.noStart H && match e with | .at_ p n => handedSound H.blocks [(p, n)] | .computed x => x.sound H.blocks | .array k => k.sound H | .each k => k.sound H | .node k => Handed.Node.sound H k
/-- Each entry is sound, and nothing is named twice, whatever the kinds. Two different places can still give the same START: such calls are outside the claim (`HeapGiven.once`), and `check` says so. -/
def handedFromSound (H : Header) (l : List HandedBy) : Bool := l.all (·.sound H) && ((l.map (·.key H)).eraseDups.length == l.length)
def HandedBy.now (H : Header) (s : State) (m : H.Held) : HandedBy → List (BitVec 64 × Nat)
  | .at_ p n => if p.address s = 0#64 then [] else [(p.address s, n)]
  | .computed x => x.block (Handed.Field.now s) (some (x.pointer.address s)) | .array k => k.now H s m | .each k => k.now H s m | .node k => Handed.Node.now H k s m
theorem HandedBy.handed_eq (H : Header) {e : HandedBy} (sound : e.sound H = true) {E : Env} {s : State} {m : H.Held} (all : All E s H.blocks m.blocks) (structs : AllStructs E s H.structs m.structs) (lists : AllLists E s H.lists m.lists) (replies : List Reply) :
    e.handed H (H.seen s replies) m = e.now H s m := by
  have sound := (Bool.and_eq_true _ _ |>.mp sound).2
  cases e with
  | at_ p n =>
    have one := handedAt_eq H sound all replies
    simp only [handedAt, List.flatMap_cons, List.flatMap_nil, List.append_nil] at one
    exact one
  | computed x => exact x.handed_eq H sound all replies
  | array k => exact k.handed_eq H sound all structs lists replies
  | each k => exact k.handed_eq H sound all structs lists replies
  | node k => exact Handed.Node.handed_eq H k replies sound all structs lists
/-- **What `check` prints is what the claim says**, for the whole list. -/
theorem handedFrom_eq (H : Header) {l : List HandedBy} (sound : handedFromSound H l = true) {E : Env} {s : State} {m : H.Held} (all : All E s H.blocks m.blocks) (structs : AllStructs E s H.structs m.structs) (lists : AllLists E s H.lists m.lists) (replies : List Reply) :
    handedFrom H l (H.seen s replies) m = l.flatMap (·.now H s m) := by
  have each := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp sound).1
  unfold handedFrom
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun e mem => e.handed_eq H (each e mem) all structs lists replies)
/-- With `.at_` alone it is the old form. -/
theorem handedFrom_at (H : Header) (places : List (Place × Nat)) : handedFrom H (places.map fun p => .at_ p.1 p.2) = handedAt H places := by
  funext y m
  unfold handedFrom handedAt
  rw [List.flatMap_map]
  rfl
/-! ## The example that `check` asks for
The example of the certificate can be a call in which an entry hands over nothing: its pointer is NULL, a condition in `only` isn't met, or the search finds no node. Then nobody would have shown a call in which this block is there.
So `check` asks for one example more for EACH entry that is not `.at_`: `∃ c, ExampleShows ... e`. The judge takes the entries from the statement. Where entries fit together, one proof serves for all; where two exclude each other, there are two examples.
WHAT IT SHOWS is only that in one allowed call this entry names a block, not that the function gives it back in that call. -/
/-- An example as in the certificate, in which the entry `e` hands over a block. -/
def ExampleShows (H : Header) (load : Load) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (maxStack : Nat) (value : H.Seen → H.Held → End H → Prop)
    (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (e : HandedBy) : Prop :=
  Example H load true none none models (fun x m => allowed x m ∧ e.handed H x m ≠ []) stack maxStack value handed
/-- With a stronger condition it is still an example: one proof with all entries serves for each of them, and for the certificate. -/
theorem Example.weaken {H : Header} {load : Load} {models : Models H.assumed} {strong allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {maxStack : Nat} {value : H.Seen → H.Held → End H → Prop}
    {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} (sub : ∀ x m, strong x m → allowed x m) (h : Example H load true none none models strong stack maxStack value handed) : Example H load true none none models allowed stack maxStack value handed := by
  obtain ⟨base, plan, E, s, own, hid, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, rest⟩ := h
  exact ⟨base, plan, E, s, own, hid, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, sub _ _ h16, rest⟩
theorem ExampleShows.example_ {H : Header} {load : Load} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {maxStack : Nat} {value : H.Seen → H.Held → End H → Prop}
    {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} {e : HandedBy} (h : ExampleShows H load models allowed stack maxStack value handed e) : Example H load true none none models allowed stack maxStack value handed :=
  Example.weaken (fun _ _ x => x.1) h
/-- One example in which every entry of `l` hands over a block is one for each of them. -/
theorem Example.shows {H : Header} {load : Load} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {maxStack : Nat} {value : H.Seen → H.Held → End H → Prop}
    {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} {l : List HandedBy} (h : Example H load true none none models (fun x m => allowed x m ∧ ∀ e ∈ l, e.handed H x m ≠ []) stack maxStack value handed) :
    ∀ e ∈ l, ExampleShows H load models allowed stack maxStack value handed e :=
  fun e mem => Example.weaken (fun _ _ x => ⟨x.1, x.2 e mem⟩) h
#print axioms Handed.startOf_natural
#print axioms handedFrom_eq
#print axioms handedFrom_at
#print axioms Example.shows
#print axioms ExampleShows.example_
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
