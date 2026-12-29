/- Written by tools/open_door/listing.py. Do not edit.
Function tree_get of the program file with sha256
f5af66480f3498c70bcad3b3b1c364e340b6bea0df35cf20ee91420c4a5f9043.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x400940  0xaa0003e3  .orr ⟨1, 0, 0, 0, 31, 3⟩
     1 0x400944  0xaa0203e0  .orr ⟨1, 0, 2, 0, 31, 0⟩
     2 0x400948  0xb50000a3  .cbnz ⟨1, 5, 3⟩
     3 0x40094c  0x14000008  .jump 8
     4 0x400950  0xa9400c64  .ldp ⟨1, 0, 3, 3, 4⟩
     5 0x400954  0x9a849063  .csel ⟨1, 4, 9, 3, 3⟩
     6 0x400958  0xb40000a3  .cbz ⟨1, 5, 3⟩
     7 0x40095c  0xf9400864  .ldrU ⟨1, 2, 3, 4⟩
     8 0x400960  0xeb01009f  .subsShift ⟨1, 0, 1, 0, 4, 31⟩
     9 0x400964  0x54ffff61  .condBranch ⟨524283, 1⟩
    10 0x400968  0xf9400c60  .ldrU ⟨1, 3, 3, 0⟩
    11 0x40096c  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace OpenDoor.tree_get
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .orr ⟨1, 0, 0, 0, 31, 3⟩
  | 1 => .orr ⟨1, 0, 2, 0, 31, 0⟩
  | 2 => .cbnz ⟨1, 5, 3⟩
  | 3 => .jump 8
  | 4 => .ldp ⟨1, 0, 3, 3, 4⟩
  | 5 => .csel ⟨1, 4, 9, 3, 3⟩
  | 6 => .cbz ⟨1, 5, 3⟩
  | 7 => .ldrU ⟨1, 2, 3, 4⟩
  | 8 => .subsShift ⟨1, 0, 1, 0, 4, 31⟩
  | 9 => .condBranch ⟨524283, 1⟩
  | 10 => .ldrU ⟨1, 3, 3, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 12
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 4 then 8 else if i = 7 then 8 else if i = 10 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x400940, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xaa0003e3, 0xaa0203e0, 0xb50000a3, 0x14000008, 0xa9400c64, 0x9a849063, 0xb40000a3, 0xf9400864, 0xeb01009f, 0x54ffff61, 0xf9400c60, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end OpenDoor.tree_get
end
