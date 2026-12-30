/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
/-! Trials for JointHandedFrom.lean: each constructor once right and once wrong, NULL and a missing struct, and two computed starts that meet. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint.FromTrials
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
open Handed
set_option autoImplicit false

/-- The struct of a table at x1, and the same struct if it is only filled. -/
def parts : List Part := [⟨10, 1, 1, []⟩, ⟨11, 1, 1, []⟩, ⟨12, 4, 1, []⟩, ⟨16, 8, 1, []⟩, ⟨24, 8, 1, []⟩]
def table : Block := ⟨.reg 1, 48, 8, parts, .read, false, false⟩
def filled : Block := ⟨.reg 1, 48, 8, parts, .fill, false, false⟩
def flags : Handed.Field := ⟨.reg 1, 10, 1⟩
def lsizenode : Handed.Field := ⟨.reg 1, 11, 1⟩
def asize : Handed.Field := ⟨.reg 1, 12, 4⟩
def hash : Handed.From := { pointer := .stored (.reg 1) 24, before := { more := [(.above lsizenode 2, 8)] }, size := { each := some (24, .twoTo lsizenode), more := [(.above lsizenode 2, 8)] }, only := [.clear flags 6] }
def array : Handed.From := { pointer := .stored (.reg 1) 16, before := { each := some (8, .field asize) }, size := { fixed := 4, each := some (9, .field asize) } }

/-! ## What check asks the kernel for -/
theorem hash_sound : hash.sound [table] = true := by decide +kernel
theorem array_sound : array.sound [table] = true := by decide +kernel
theorem only_filled : hash.sound [filled] = false := by decide +kernel
theorem bit_outside : ({ hash with only := [.clear flags 8] } : Handed.From).sound [table] = false := by decide +kernel
theorem no_such_field : ({ hash with only := [.above ⟨.reg 1, 9, 1⟩ 2] } : Handed.From).sound [table] = false := by decide +kernel
theorem wrong_width : ({ array with before := { each := some (8, .field ⟨.reg 1, 12, 8⟩) } } : Handed.From).sound [table] = false := by decide +kernel
theorem another_struct : ({ hash with only := [.clear ⟨.reg 0, 10, 1⟩ 6] } : Handed.From).sound [table] = false := by decide +kernel
theorem power_of_four_bytes : ({ array with size := { each := some (24, .twoTo asize) } } : Handed.From).sound [table] = false := by decide +kernel
theorem no_pointer : ({ array with pointer := .stored (.reg 1) 12 } : Handed.From).sound [table] = false := by decide +kernel

/-! ## What the numbers mean. `now f l a`: flags, lsizenode, asize -/
def now (f l a : Nat) : Handed.Field → Option Nat := fun x => if x = flags then some f else if x = lsizenode then some l else if x = asize then some a else none
theorem hash_small : hash.block (now 0 2 0) (some 0x1000#64) = [(0x1000#64, 96)] := by decide +kernel
theorem hash_large : hash.block (now 0 3 0) (some 0x1000#64) = [(0xff8#64, 200)] := by decide +kernel
theorem hash_shared : hash.block (now 64 3 0) (some 0x1000#64) = [] := by decide +kernel
theorem hash_other_bits : hash.block (now 0xbf 0 0) (some 0x1000#64) = [(0x1000#64, 24)] := by decide +kernel
theorem array_ten : array.block (now 0 0 10) (some 0x1000#64) = [(0xfb0#64, 94)] := by decide +kernel
theorem array_null : array.block (now 0 0 10) (some 0#64) = [] := by decide +kernel
theorem array_absent : array.block (now 0 0 10) none = [] := by decide +kernel
theorem struct_absent : array.block (fun _ => none) (some 0x1000#64) = [] := by decide +kernel
/-- More taken off than the pointer holds, or exactly as much: the start is 0, and the claim asks that no block handed over is there. -/
theorem below_zero : array.block (now 0 0 0x201) (some 0x1000#64) = [(0#64, 4621)] := by decide +kernel
theorem just_zero : array.block (now 0 0 0x200) (some 0x1000#64) = [(0#64, 4612)] := by decide +kernel
theorem zero_refused {own : Own} {E : Env} {n : Nat} {bs : List (BitVec 64 × Nat)} (mem : (0#64, n) ∈ bs) : ¬ HeapGiven own E bs := fun h => (h.given _ mem).1 rfl

/-! ## Two different pointers, one start -/
theorem meet : hash.block (now 0 3 2) (some 0x1008#64) ++ array.block (now 0 3 2) (some 0x1010#64) = [(0x1000#64, 200), (0x1000#64, 22)] := by decide +kernel
/-- The premise of the claim can't be shown for such a call. -/
theorem meet_refused {own : Own} {E : Env} : ¬ HeapGiven own E (hash.block (now 0 3 2) (some 0x1008#64) ++ array.block (now 0 3 2) (some 0x1010#64)) := by
  rw [meet]
  intro h
  exact absurd h.once (by decide)
/-- Two kinds that meet: the block at `node` as `.at_`, and the array part. -/
theorem meet_kinds : blockAt 24 (some 0x1000#64) ++ array.block (now 0 0 2) (some 0x1010#64) = [(0x1000#64, 24), (0x1000#64, 22)] := by decide +kernel
theorem meet_kinds_refused {own : Own} {E : Env} : ¬ HeapGiven own E (blockAt 24 (some 0x1000#64) ++ array.block (now 0 0 2) (some 0x1010#64)) := by
  rw [meet_kinds]
  intro h
  exact absurd h.once (by decide)

/-! ## The list -/
abbrev header (code : BitVec 64 → Code) : Header := { code, blocks := [table], kept := 18, answer := .void }
theorem list_sound (code : BitVec 64 → Code) : handedFromSound (header code) [.computed hash, .computed array, .at_ (.reg 1) 48] = true := rfl
theorem place_twice (code : BitVec 64 → Code) : handedFromSound (header code) [.computed array, .at_ (.stored (.reg 1) 16) 0] = false := rfl
theorem one_wrong (code : BitVec 64 → Code) : handedFromSound (header code) [.at_ (.reg 1) 48, .computed { hash with only := [.clear flags 8] }] = false := rfl
/-! ## An array of structs as a block, and a pointer in each struct -/
def masks : StructArray := { first := ⟨.reg 0, 24, 8, [⟨0, 4, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, count := .endsAt (.reg 2) }
/-- The same array, ended by an entry that lies behind the last struct. -/
def ended : StructArray := { masks with count := .until 8 8 [(0, 0)] }
abbrev rows (t : StructArray) (code : BitVec 64 → Code) : Header := { code, structs := [t], kept := 18, answer := .void }
theorem rows_sound (code : BitVec 64 → Code) : handedFromSound (rows masks code) [.array ⟨0⟩, .each ⟨0, 8⟩] = true := rfl
theorem S1_four_bytes (code : BitVec 64 → Code) : handedFromSound (rows masks code) [.each ⟨0, 0⟩] = false := rfl
theorem S1_no_field (code : BitVec 64 → Code) : handedFromSound (rows masks code) [.each ⟨0, 16⟩] = false := rfl
theorem S2_no_array (code : BitVec 64 → Code) : handedFromSound (rows masks code) [.array ⟨1⟩] = false := rfl
theorem S2_no_array_each (code : BitVec 64 → Code) : handedFromSound (rows masks code) [.each ⟨1, 8⟩] = false := rfl
/-- The same place in two entries of different kinds. -/
theorem S3_two_kinds (code : BitVec 64 → Code) : handedFromSound (rows masks code) [.at_ (.reg 0) 24, .array ⟨0⟩] = false := rfl
theorem S3_each_twice (code : BitVec 64 → Code) : handedFromSound (rows masks code) [.each ⟨0, 8⟩, .each ⟨0, 8⟩] = false := rfl
theorem S4_until (code : BitVec 64 → Code) : handedFromSound (rows ended code) [.array ⟨0⟩] = false := rfl
/-- Only the block is refused there; the pointers in its structs may still be named. -/
theorem S4_until_each (code : BitVec 64 → Code) : handedFromSound (rows ended code) [.each ⟨0, 8⟩] = true := rfl
/-! ## A node found by a search -/
namespace TryNode
def face : Place := .stored (.stored (.reg 0) 0) 808
def node (parts : List Part) : Block := ⟨.stored face 200, 24, 8, parts, .update, false, false⟩
def three : List Part := [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩]
def structsOf : List Block := [⟨.reg 0, 96, 8, [⟨0, 8, 1, []⟩, ⟨88, 8, 1, []⟩], .update, false, false⟩, ⟨.stored (.reg 0) 0, 816, 8, [⟨808, 8, 1, []⟩], .read, false, false⟩, ⟨face, 248, 8, [⟨160, 8, 1, []⟩, ⟨176, 8, 1, []⟩, ⟨200, 8, 1, []⟩, ⟨208, 8, 1, []⟩], .update, false, false⟩]
def listHeader (c : BitVec 64 → Code) (l : ListArg) : Header := { code := c, kept := 18, answer := .void, blocks := structsOf, lists := [l] }
def right : ListArg := ⟨⟨.stored face 200, 8, 0⟩, node three⟩
/-- The node whose field at 16 equals `[x0 + 88]`. -/
example (c : BitVec 64 → Code) : Handed.Node.sound (listHeader c right) ⟨0, 16, .stored (.reg 0) 88⟩ = true := by rfl
/-- Refused: a field that is not declared; a list that isn't there; the link itself; a number that no described struct holds; a node that begins before its link target; a link that is not told. -/
example (c : BitVec 64 → Code) : Handed.Node.sound (listHeader c right) ⟨0, 12, .stored (.reg 0) 88⟩ = false := by rfl
example (c : BitVec 64 → Code) : Handed.Node.sound (listHeader c right) ⟨1, 16, .stored (.reg 0) 88⟩ = false := by rfl
example (c : BitVec 64 → Code) : Handed.Node.sound (listHeader c right) ⟨0, 8, .stored (.reg 0) 88⟩ = false := by rfl
example (c : BitVec 64 → Code) : Handed.Node.sound (listHeader c right) ⟨0, 16, .stored (.reg 0) 80⟩ = false := by rfl
example (c : BitVec 64 → Code) : Handed.Node.sound (listHeader c ⟨⟨.stored face 200, 8, 8⟩, node three⟩) ⟨0, 16, .stored (.reg 0) 88⟩ = false := by rfl
example (c : BitVec 64 → Code) : Handed.Node.sound (listHeader c ⟨⟨.stored face 200, 8, 0⟩, node [⟨0, 8, 1, []⟩, ⟨16, 8, 1, []⟩]⟩) ⟨0, 16, .stored (.reg 0) 88⟩ = false := by rfl
def c3 (p n d : BitVec 64) : Contents three := (#v[p], #v[n], #v[d], ())
/-- Two nodes with the same number: the first. None: no block. -/
example : Handed.Node.search (ps := three) 8 16 24 7 0x100 [c3 0 0x200 5, c3 0x100 0x300 7, c3 0x200 0 7] = [(0x200, 24)] := by decide
example : Handed.Node.search (ps := three) 8 16 24 9 0x100 [c3 0 0x200 5, c3 0x100 0x300 7, c3 0x200 0 7] = [] := by decide
/-- In the list: beside an entry of another kind; twice refused; and refused in the list, too, if the field isn't declared. -/
example (c : BitVec 64 → Code) : handedFromSound (listHeader c right) [.node ⟨0, 16, .stored (.reg 0) 88⟩, .at_ (.reg 0) 96] = true := by rfl
example (c : BitVec 64 → Code) : handedFromSound (listHeader c right) [.node ⟨0, 16, .stored (.reg 0) 88⟩, .node ⟨0, 16, .stored (.reg 0) 88⟩] = false := by rfl
example (c : BitVec 64 → Code) : handedFromSound (listHeader c right) [.node ⟨0, 12, .stored (.reg 0) 88⟩, .at_ (.reg 0) 96] = false := by rfl
end TryNode
#print axioms hash_sound
#print axioms hash_large
#print axioms meet_refused
#print axioms meet_kinds_refused
#print axioms list_sound
end CertiFFI.Card.Entry.CallSafety.Claim.Joint.FromTrials
end
