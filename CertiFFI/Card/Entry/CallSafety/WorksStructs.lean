/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Works

/-! Definitions only.
ARRAYS OF STRUCTS: structs of one layout, one directly behind the other, as many as the call says. If wanted, a field of each struct holds the address of a text.
Struct `i` is a `Block`, and the text behind it an `ArrayArg`, in the words of Works.lean; only the number of them is new.
Not here: structs linked by pointers (`Chained` in Works.lean), a struct behind a pointer in a chosen entry, `or null` for the whole array: a start at NULL is covered if there are 0 structs.

NOT SAID, beside what `Works` leaves open:
* that an end entry exists. With `until` the caller owes it. Of the end entry only the named field may be read, and nothing behind it;
* what stands in an array that is `gone` afterwards, nor that the function gives it back, or only once: the message must name each such array and say this;
* that two texts lie apart. All of them are only read, and linkers put equal texts in one place. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- The lengths that are known without reading the array. `none` for every other one; the header check refuses those. -/
def Length.known (s : State) : Length → Option Nat
  | .fixed n => some n
  | .reg r => some (arg 64 s r).toNat
  | .sum k ts => some (ts.foldl (fun n t => n + t.1 * (arg 64 s t.2).toNat) k)
  | .stored p o z => some (if p.address s = 0 then 0 else (Memory.number (memory s) (p.address s + BitVec.ofNat 64 o) z).toNat)
  | .computed a plus over times => some (a.length s plus over times)
  | _ => none

/-- How many structs there are. `is`: a number known at the call. `endsAt`: at this place stands the address behind the last one.
`until`: up to the first struct whose `size`-byte field at `offset` has a value in `stop`. That one is the end entry and does not count. -/
inductive Count | is (l : Length) | endsAt (p : Place) | until (offset size : Nat) (stop : Ranges)

/-- `first` is the first struct, with its layout and use. `texts`: the offsets of the fields that hold the address of a text ended by a 0 byte.
`gone`: the function works with the contents, but afterwards the claim says nothing about these bytes. For an array that the function gives back; that it does so, and only once, is NOT said. -/
structure StructArray where (first : Block) (count : Count) (texts : List Nat := []) (gone : Bool := false)
/-- What the model gives back: contents, as `use` says, or nothing if the array is gone. -/
def StructArray.after (t : StructArray) : Use := match t.gone with | true => .scratch | false => t.first.use
/-- Struct `i`. -/
def StructArray.at (t : StructArray) (i : Nat) : Block := { t.first with place := .after t.first.place (t.first.size * i) }
/-- The text behind the field at `offset` of struct `i`. The 0 byte belongs to it, as everywhere with `upTo`. -/
def StructArray.text (t : StructArray) (i offset : Nat) : ArrayArg := ⟨1, .stored (t.at i).place offset, .upTo [(0, 0)] none, .read⟩

/-- The contents of one struct, and its texts in the order of `texts`. -/
structure StructRow (t : StructArray) where (fields : Contents t.first.parts) (texts : List (List (BitVec 8)))

def StructArray.Counted (t : StructArray) (s : State) (n : Nat) : Prop :=
  match t.count with
  | .is l => l.known s = some n
  | .endsAt p => p.address s = (t.at n).base s
  | .until o z stop => (∀ i < n, ¬ stop.has (number (memory s) ((t.at i).base s + BitVec.ofNat 64 o) z).toNat) ∧
      stop.has (number (memory s) ((t.at n).base s + BitVec.ofNat 64 o) z).toNat ∧ Access.ReadGrant s ((t.at n).base s + BitVec.ofNat 64 o) z

/-- What must hold at the call. `low` leaves room for one struct more, so that the address behind the last one doesn't wrap. -/
structure StructsGiven (t : StructArray) (E : Env) (s : State) (xs : List (StructRow t)) : Prop where
  count : t.Counted s xs.length
  /-- Said here, too, for an array without structs: there `each` says nothing, but with `until` the field of the end entry is read. -/
  aligned : (t.first.base s).toNat % t.first.align = 0
  low : (t.first.base s).toNat + t.first.size * (xs.length + 1) ≤ 2^55
  each : ∀ i (h : i < xs.length), BlockGiven (t.at i) E s xs[i].fields
  texts : ∀ i (h : i < xs.length), xs[i].texts.length = t.texts.length ∧
    ∀ k (a : k < t.texts.length) (b : k < xs[i].texts.length), ArrayGiven (t.text i t.texts[k]) E s xs[i].texts[k]

/-- Two areas whose number is fixed: the structs, and the field of the end entry that may be read (0 bytes without `until`). -/
def StructArray.areas (t : StructArray) (s : State) (n : Nat) : List Area :=
  [⟨t.first.use.writes, t.first.base s, t.first.size * n⟩,
    match t.count with | .until o z _ => ⟨false, (t.at n).base s + BitVec.ofNat 64 o, z⟩ | _ => ⟨false, t.first.base s, 0⟩]
/-- One area for each text. How many there are depends on the call, so they stand at the very end of the list of areas. -/
def StructArray.textAreas (t : StructArray) (s : State) (xs : List (StructRow t)) : List Area :=
  (List.range xs.length).flatMap fun i => (List.range t.texts.length).map fun k =>
    ⟨false, (t.text i (t.texts.getD k 0)).place.address s, ((xs[i]?.map (·.texts)).getD [] |>.getD k []).length⟩

/-- Afterwards: as many structs as before, each holds what the model gives. -/
def StructsAfter (t : StructArray) (s : State) (V : Bytes) (n : Nat) (ys : List (Contents t.first.parts)) : Prop :=
  ys.length = n ∧ ∀ i (h : i < ys.length), WrittenBlock s (t.at i) V ys[i]

/-! ## Lists of them, for the claim -/
def StructRows : List StructArray → Type | [] => Unit | t :: ts => List (StructRow t) × StructRows ts
def StructResults : List StructArray → Type | [] => Unit | t :: ts => Back t.after false (List (Contents t.first.parts)) × StructResults ts
def AllStructs (E : Env) (s : State) : (ts : List StructArray) → StructRows ts → Prop
  | [], _ => True
  | t :: ts, x => StructsGiven t E s x.1 ∧ AllStructs E s ts x.2
def structAreas (s : State) : (ts : List StructArray) → StructRows ts → List Area
  | [], _ => []
  | t :: ts, x => t.areas s x.1.length ++ structAreas s ts x.2
def textAreas (s : State) : (ts : List StructArray) → StructRows ts → List Area
  | [], _ => []
  | t :: ts, x => t.textAreas s x.1 ++ textAreas s ts x.2
def AllStructsAfter (s : State) (V : Bytes) : (ts : List StructArray) → StructRows ts → StructResults ts → Prop
  | [], _, _ => True
  | t :: ts, x, y => (match Back.option t.after false y.1 with | some z => StructsAfter t s V x.1.length z | none => True) ∧ AllStructsAfter s V ts x.2 y.2

/-- In the example call each array has at least two structs. -/
def LongStructs : (ts : List StructArray) → StructRows ts → Prop | [], _ => True | _ :: ts, x => 2 ≤ x.1.length ∧ LongStructs ts x.2

/-! ## Header check -/
/-- The registers that hold a number of structs. -/
def StructArray.counts (t : StructArray) : List Nat := match t.count with
  | .is (.reg r) | .is (.computed (.reg r _ _) _ _ _) => [r]
  | .is (.sum _ ts) => ts.map (·.2)
  | _ => []
def StructArray.end? (t : StructArray) : Option Nat := match t.count with | .endsAt p => p.direct | _ => none
def StructArray.registers (t : StructArray) : List Nat := t.first.place.direct.toList ++ t.end?.toList ++ t.counts
/-- One array of structs. Read or updated, no `or null`, no `loose`; `gone` only if it is updated. `until` names a declared field without a range of its own, and only where nothing is written: else the function
could move the end. A text hangs on a declared 8-byte field, and only where nothing is written: else the pointer could be another one afterwards. -/
def StructArray.fine (blocks : List Block) (t : StructArray) : Bool :=
  t.first.sound (t.first :: blocks) && t.first.use.reads && !t.first.null && !t.first.loose && !t.first.parts.isEmpty && (!t.gone || t.first.use.writes) &&
    (t.texts.all fun o => !t.first.use.writes && t.first.parts.any fun p => p.offset == o && p.size == 8 && p.valid.isEmpty) &&
    pairwise (fun a b => a != b) t.texts &&
    match t.count with
    | .is l => (match l with | .fixed _ | .reg _ | .sum _ _ | .stored _ _ _ | .computed _ _ _ _ => true | _ => false) && lengthSound blocks ⟨1, t.first.place, l, t.first.use⟩
    | .endsAt p => p.sound blocks false && (match p.direct with | some r => decide (r < 8) | none => true)
    | .until o z stop => !t.first.use.writes && !stop.isEmpty && stop.sound (8 * z) && t.first.parts.any fun p => p.offset == o && p.size == z && p.valid.isEmpty
/-- All of them beside the rest of the header. Stricter than needed: an array of structs shares its root with nothing else, its register has no second meaning, and a register that
counts structs only counts. `others`: pointers that the header names elsewhere. NOT checked: a number in memory that is the length of an array of structs and a pointer as well. -/
def structsSound (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (others : List Place) (ts : List StructArray) : Bool :=
  let rows := registerRows blocks arrays inputs
  let own := ts.flatMap fun t => t.first.place.direct.toList ++ t.end?.toList
  ts.all (StructArray.fine blocks) && pairwise (fun a b => a.first.place.split.1 != b.first.place.split.1) ts && pairwise (fun a b => a != b) own &&
    (own.all fun r => rows.all fun w => w.1 != r) &&
    (ts.all fun t => blocks.all (fun b => b.place.split.1 != t.first.place.split.1) && arrays.all fun a => a.place.split.1 != t.first.place.split.1) &&
    (others.all fun p => ts.all fun t => p.split.1 != t.first.place.split.1 && (match p.direct with | some r => !t.registers.contains r | none => true)) &&
    ts.all fun t => t.counts.all fun r => !own.contains r && rows.all fun w => w.1 != r || w.2 == .count
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
