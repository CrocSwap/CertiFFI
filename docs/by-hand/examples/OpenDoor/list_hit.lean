/- Written by tools/open_door/listing.py. Do not edit.
Function list_hit of the program file with sha256
f5af66480f3498c70bcad3b3b1c364e340b6bea0df35cf20ee91420c4a5f9043.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x400900  0xaa0003e2  .orr ⟨1, 0, 0, 0, 31, 2⟩
     1 0x400904  0xb5000080  .cbnz ⟨1, 4, 0⟩
     2 0x400908  0x1400000b  .jump 11
     3 0x40090c  0xf9400042  .ldrU ⟨1, 0, 2, 2⟩
     4 0x400910  0xb4000122  .cbz ⟨1, 9, 2⟩
     5 0x400914  0xf9400440  .ldrU ⟨1, 1, 2, 0⟩
     6 0x400918  0xeb01001f  .subsShift ⟨1, 0, 1, 0, 0, 31⟩
     7 0x40091c  0x54ffff81  .condBranch ⟨524284, 1⟩
     8 0x400920  0xb9401041  .ldrU ⟨0, 4, 2, 1⟩
     9 0x400924  0x52800020  .movz ⟨0, 0, 1, 0⟩
    10 0x400928  0x0b000021  .addShift ⟨0, 0, 0, 0, 1, 1⟩
    11 0x40092c  0xb9001041  .strU ⟨0, 4, 2, 1⟩
    12 0x400930  0xd65f03c0  .ret ⟨30⟩
    13 0x400934  0x52800000  .movz ⟨0, 0, 0, 0⟩
    14 0x400938  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace OpenDoor.list_hit
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .orr ⟨1, 0, 0, 0, 31, 2⟩
  | 1 => .cbnz ⟨1, 4, 0⟩
  | 2 => .jump 11
  | 3 => .ldrU ⟨1, 0, 2, 2⟩
  | 4 => .cbz ⟨1, 9, 2⟩
  | 5 => .ldrU ⟨1, 1, 2, 0⟩
  | 6 => .subsShift ⟨1, 0, 1, 0, 0, 31⟩
  | 7 => .condBranch ⟨524284, 1⟩
  | 8 => .ldrU ⟨0, 4, 2, 1⟩
  | 9 => .movz ⟨0, 0, 1, 0⟩
  | 10 => .addShift ⟨0, 0, 0, 0, 1, 1⟩
  | 11 => .strU ⟨0, 4, 2, 1⟩
  | 12 => .ret ⟨30⟩
  | 13 => .movz ⟨0, 0, 0, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 15
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 3 then 8 else if i = 5 then 8 else if i = 8 then 4 else if i = 11 then 4 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x400900, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xaa0003e2, 0xb5000080, 0x1400000b, 0xf9400042, 0xb4000122, 0xf9400440, 0xeb01001f, 0x54ffff81, 0xb9401041, 0x52800020, 0x0b000021, 0xb9001041, 0xd65f03c0, 0x52800000, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end OpenDoor.list_hit
end
