/- Written by tools/open_door/listing.py. Do not edit.
Function list_find of the program file with sha256
f5af66480f3498c70bcad3b3b1c364e340b6bea0df35cf20ee91420c4a5f9043.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x4008d4  0xb5000080  .cbnz ⟨1, 4, 0⟩
     1 0x4008d8  0x14000006  .jump 6
     2 0x4008dc  0xf9400000  .ldrU ⟨1, 0, 0, 0⟩
     3 0x4008e0  0xb40000a0  .cbz ⟨1, 5, 0⟩
     4 0x4008e4  0xf9400402  .ldrU ⟨1, 1, 0, 2⟩
     5 0x4008e8  0xeb01005f  .subsShift ⟨1, 0, 1, 0, 2, 31⟩
     6 0x4008ec  0x54ffff81  .condBranch ⟨524284, 1⟩
     7 0x4008f0  0xd65f03c0  .ret ⟨30⟩
     8 0x4008f4  0xd2800000  .movz ⟨1, 0, 0, 0⟩
     9 0x4008f8  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace OpenDoor.list_find
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .cbnz ⟨1, 4, 0⟩
  | 1 => .jump 6
  | 2 => .ldrU ⟨1, 0, 0, 0⟩
  | 3 => .cbz ⟨1, 5, 0⟩
  | 4 => .ldrU ⟨1, 1, 0, 2⟩
  | 5 => .subsShift ⟨1, 0, 1, 0, 2, 31⟩
  | 6 => .condBranch ⟨524284, 1⟩
  | 7 => .ret ⟨30⟩
  | 8 => .movz ⟨1, 0, 0, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 10
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 2 then 8 else if i = 4 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x4008d4, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xb5000080, 0x14000006, 0xf9400000, 0xb40000a0, 0xf9400402, 0xeb01005f, 0x54ffff81, 0xd65f03c0, 0xd2800000, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end OpenDoor.list_find
end
