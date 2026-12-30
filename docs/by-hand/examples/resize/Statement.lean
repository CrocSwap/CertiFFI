/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
import CertiFFI.Card.Entry.CallSafety.JointHeapJump
import CertiFFI.Card.Entry.CallSafety.KnownCall
import CertiFFI.Card.Entry.CallSafety.MemorySignedAnywhere
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import OpenDoor.resize
import OpenDoor.resize.Paths
/-! Our own example, `resize` (resize.c): a text gets room for `n` bytes, and as much of the old text as fits stays.
The program brings its own allocator, as three pointers in a struct: `alloc` for the first block, `renew` for a block that is there already, `release` for n = 0.
ASSUMED of them, and compared with no code: `alloc` gives NULL or a new block; `renew` gives NULL, and then the old block is still there, or a block with the old bytes, as many as fit, and then the old one is gone; `release` takes a block back. All three belong to one allocator. -/
noncomputable section
namespace OpenDoor.resize
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-! ## The program -/
def fields : List Memory.Part := [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩]
def slots : List Memory.Part := [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩]
/-- struct holder: the text and its size. -/
def holder : Memory.Block := ⟨.reg 0, 16, 8, fields, .update, false, false⟩
/-- struct pool: alloc, renew, release. -/
def pool : Memory.Block := ⟨.reg 1, 24, 8, slots, .read, false, false⟩
/-- The old text, `size` bytes. -/
def text : ArrayArg := ⟨1, .stored (.reg 0) 0, .stored (.reg 0) 8 8, .read⟩
def alloc : Assumption :=
  { entry := .behind (.stored (.reg 1) 0), calls := [0x484], room := 64, outside := .system (.gives (.reg 1) (.every 1)), says := .library (.allocator (.gives (.reg 1) (.every 1)) false) }
def renew : Assumption :=
  { entry := .behind (.stored (.reg 1) 8), calls := [0x45c], room := 64, outside := .system (.moves 1 (.reg 2) (.every 1)), says := .library (.allocator (.moves 1 (.reg 2) (.every 1)) false) }
def takesOne : Described := { library := true, inputs := [⟨1, 0, 64, []⟩], answer := .void, allowed := fun _ _ => True }
def release : Assumption := { entry := .behind (.stored (.reg 1) 16), calls := [0x448], room := 64, outside := .system (.takes 1), says := .described takesOne }
abbrev header : Header :=
  { code, blocks := [holder, pool], arrays := [text], inputs := [⟨2, 0, 64, []⟩], assumed := [alloc, renew, release],
    listed := [0, 1, 2], free18 := true, kept := 18, answer := .bits 0 0 32 }
abbrev user : takesOne.Model := fun _ _ out => out.fresh = []
abbrev models : Models header.assumed := ((), (), user, ())
/-- The caller hands over the block with the old text, if there is one. -/
abbrev handed := handedFrom header [.computed { pointer := .stored (.reg 0) 0, size := { each := some (1, .field ⟨.reg 0, 8, 8⟩) } }]

/-! ## The request -/
def old (m : header.Held) : BitVec 64 := (show Vector (BitVec 64) 1 from m.blocks.1.1)[0]
def was (m : header.Held) : BitVec 64 := (show Vector (BitVec 64) 1 from m.blocks.1.2.1)[0]
def bytes_ (m : header.Held) : List (BitVec 8) := m.arrays.1
/-- There is a text exactly if its size is not 0, and the three pointers of the allocator are there. -/
def allowed (_ : header.Seen) (m : header.Held) : Prop :=
  (old m = 0#64 ↔ was m = 0#64) ∧ (show Vector (BitVec 64) 1 from m.blocks.2.1.1)[0] ≠ 0#64 ∧ (show Vector (BitVec 64) 1 from m.blocks.2.1.2.1)[0] ≠ 0#64 ∧ (show Vector (BitVec 64) 1 from m.blocks.2.1.2.2.1)[0] ≠ 0#64
def left (p n : BitVec 64) : header.Left := ⟨((#v[p], #v[n], ()), (), ()), ((), ()), (), (), (), ()⟩
/-- The new text: as many of the old bytes as fit; of the bytes behind them nothing is known. -/
def kept (m : header.Held) (n : BitVec 64) : List (Option (BitVec 8)) := ((bytes_ m).take n.toNat).map some ++ List.replicate (n.toNat - (bytes_ m).length) none
def gone (m : header.Held) : List (BitVec 64) := if old m = 0#64 then [] else [old m]
/-- Result 0: nothing has changed, and the old block is still there. -/
def failEnd (m : header.Held) : End header := .returns ⟨0#32, (), left (old m) (was m), []⟩
/-- Result 1: the new block and its size stand in the struct, and the old block is gone. -/
def okEnd (m : header.Held) (p n : BitVec 64) (new : List Fresh) : End header := .returns ⟨1#32, (), left p n, new⟩ [] (gone m)
/-- The one request: which of the three functions is called, and with what. -/
def request (x : header.Seen) (m : header.Held) : End header :=
  if x.x 2 = 0#64 then .asks 2 ([(old m).toNat], (), ⟨(), (), (), (), (), (), ()⟩)
  else if old m = 0#64 then .asks 0 [some (x.x 1), some (x.x 2)] else .asks 1 [some (x.x 1), some (old m), some (x.x 2)]
def value (x : header.Seen) (m : header.Held) : End header :=
  if x.x 2 = 0#64 ∧ old m = 0#64 then okEnd m 0#64 0#64 [] else
  match x.replies with
  | [] => request x m
  | r :: _ => if x.x 2 = 0#64 then okEnd m 0#64 0#64 [] else if r.x0 = 0#64 then failEnd m else okEnd m r.x0 (x.x 2) [⟨r.x0, kept m (x.x 2)⟩]
theorem header_sound : header.sound 96 = true := by decide +kernel
end OpenDoor.resize
end
