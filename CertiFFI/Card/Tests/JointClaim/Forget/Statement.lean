/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointGoneRules
import CertiFFI.Card.Entry.CallSafety.ListTakeOut
/-! Our own example (forget.c): takes the first item with this data out of a list with links in both directions and gives it to `free`. 1 if there was one, 0 if not.
CONDITIONAL on `free`: assumed, not proved. No tool compares the two layouts with the C types.

    struct item { struct item *prev, *next; void *data; };
    struct list { struct item *first, *last; };                                                              -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open IsaWitness.Std
set_option autoImplicit false
/-- x0: `struct list`, 16 bytes: `first` at 0, `last` at 8. -/
abbrev ends : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .update, false, false⟩
/-- The items, from `first` over `next` at 8 up to a 0 pointer. 24 bytes each: `prev` at 0, `next` at 8, `data` at 16. -/
abbrev items : ListArg := ⟨⟨.stored (.reg 0) 0, 8, 0⟩, ⟨.stored (.reg 0) 0, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩], .update, false, false⟩⟩
/-- `free` at 0x407590, called at two places, on every way at most once. 4608 bytes of stack are the author's number. Counted from the machine code of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9), `free` can need 1,568, in a rare case 4,368; that is a count, not a proof. -/
abbrev release : Assumption := { entry := .at_ 0x407590, room := 4608, calls := [0x400b30, 0x400b54], outside := .system (.takes 0), says := .library .free }
abbrev header (code : BitVec 64 → Code) : Header := { code, blocks := [ends], lists := [items], assumed := [release], free18 := true, kept := 18, answer := .bits 0 0 32 }
variable {code : BitVec 64 → Code}
abbrev Item := Contents items.node.parts
def Item.prev (e : Item) : BitVec 64 := (show Vector (BitVec 64) 1 from e.1)[0]
def Item.next (e : Item) : BitVec 64 := (show Vector (BitVec 64) 1 from e.2.1)[0]
def Item.data (e : Item) : BitVec 64 := (show Vector (BitVec 64) 1 from e.2.2.1)[0]
def item (prev next data : BitVec 64) : Item := (#v[prev], #v[next], #v[data], ())
/-- What stands in memory at the call. -/
def nodes (m : (header code).Held) : List Item := m.lists.1
def firstOf (m : (header code).Held) : BitVec 64 := (show Vector (BitVec 64) 1 from (show Contents ends.parts from m.blocks.1).1)[0]
def lastAt (m : (header code).Held) : BitVec 64 := (show Vector (BitVec 64) 1 from (show Contents ends.parts from m.blocks.1).2.1)[0]
/-- Where item `i` stands, and its two links. -/
def at_ (m : (header code).Held) : Nat → BitVec 64 := nodeAt (firstOf m) ((nodes m).map Item.next)
def nextOf (es : List Item) (i : Nat) : BitVec 64 := (es[i]?.map Item.next).getD 0
def prevOf (es : List Item) (i : Nat) : BitVec 64 := (es[i]?.map Item.prev).getD 0
/-- WHICH CALLS: `data` is not NULL, and the list is in order: each item points back to the one before it, and `last` is right. The C code would allow a call with `data` = NULL. Without order it would leave a broken list or write somewhere else; for a call that finds nothing the order is not needed, and for an empty list the statement asks that `last` is 0. -/
def allowed (c : (header code).Seen) (m : (header code).Held) : Prop := c.x 1 ≠ 0 ∧ InOrder (at_ m) (nextOf (nodes m)) (prevOf (nodes m)) (firstOf m) (lastAt m) (nodes m).length
/-- GIVEN BACK: the first item whose `data` equals x1; if there is none, nothing. -/
abbrev found : Handed.Node.Found := ⟨0, 16, .reg 1⟩
def handed : (header code).Seen → (header code).Held → List (BitVec 64 × Nat) := Handed.Node.handed (header code) found
/-- Item `k` goes: the one before it leads to the one behind it, and the other way round. The others stay as they are. What this says of item `k` itself means nothing: its memory is gone. -/
def unlinked (es : List Item) (k : Nat) : List Item := es.mapIdx fun j e =>
  item (if j = k + 1 then prevOf es k else e.prev) (if j + 1 = k then nextOf es k else e.next) e.data
def returned (r : BitVec 32) (first last : BitVec 64) (es : List Item) (gone : List (BitVec 64)) : End (header code) :=
  .returns ⟨r, (), ⟨(((#v[first], #v[last], ()) : Contents ends.parts), ()), (), (), (), (), (es, ())⟩, []⟩ [] gone
/-- AFTERWARDS. No such item: 0, and nothing has changed. Item `k` is the first: 1, it is gone, and from `first` one comes over exactly the other items, in the old order, to 0, and back; `last` is right.
If the data stands in several items, only the first goes. What `data` points to is neither read nor freed. Whoever still holds the address of the freed item must not use it. -/
def value (c : (header code).Seen) (m : (header code).Held) (e : End (header code)) : Prop :=
  match firstWith ((nodes m).map Item.data) (c.x 1) with
  | none => e = returned 0 (firstOf m) (lastAt m) (nodes m) []
  | some k =>
    let es := unlinked (nodes m) k
    let first := if k = 0 then nextOf (nodes m) k else firstOf m
    let last := if k + 1 = (nodes m).length then prevOf (nodes m) k else lastAt m
    e = returned 1 first last es [at_ m k] ∧ Stands (at_ m) (nextOf es) (prevOf es) first 0 (without (nodes m).length k) ∧ last = lastOf (at_ m) (without (nodes m).length k)
/-- 16 bytes of its own stack and 4608 for `free`. -/
theorem sound : (header code).sound 4624 = true := by rfl
theorem found_sound : Handed.Node.sound (header code) found = true := by rfl
/-- Three items at 0x100, 0x200, 0x300 with data 7, 8, 8; the second goes. -/
def three : List Item := [item 0 0x200 7, item 0x100 0x300 8, item 0x200 0 8]
example : unlinked three 1 = [item 0 0x300 7, item 0x100 0x300 8, item 0x100 0 8] := by rfl
example : firstWith (three.map Item.data) 8 = some 1 := by decide
example : firstWith (three.map Item.data) 9 = none := by decide
example : (unlinked three 0)[1]? = some (item 0 0x300 8) := by rfl
example : (unlinked three 2)[1]? = some (item 0x100 0 8) := by rfl
end CertiFFI.Card.Tests.Forget
end
#print axioms CertiFFI.Card.Tests.Forget.sound
