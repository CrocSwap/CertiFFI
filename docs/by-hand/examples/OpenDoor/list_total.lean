/- Written by tools/open_door/listing.py. Do not edit.
Function list_total of the program file with sha256
f5af66480f3498c70bcad3b3b1c364e340b6bea0df35cf20ee91420c4a5f9043.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x4008b0  0xaa0003e1  .orr ⟨1, 0, 0, 0, 31, 1⟩
     1 0x4008b4  0xd2800000  .movz ⟨1, 0, 0, 0⟩
     2 0x4008b8  0xb40000c1  .cbz ⟨1, 6, 1⟩
     3 0x4008bc  0xd503201f  .nop
     4 0x4008c0  0xb9401022  .ldrU ⟨0, 4, 1, 2⟩
     5 0x4008c4  0xf9400021  .ldrU ⟨1, 0, 1, 1⟩
     6 0x4008c8  0x8b020000  .addShift ⟨1, 0, 2, 0, 0, 0⟩
     7 0x4008cc  0xb5ffffa1  .cbnz ⟨1, 524285, 1⟩
     8 0x4008d0  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace OpenDoor.list_total
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .orr ⟨1, 0, 0, 0, 31, 1⟩
  | 1 => .movz ⟨1, 0, 0, 0⟩
  | 2 => .cbz ⟨1, 6, 1⟩
  | 3 => .nop
  | 4 => .ldrU ⟨0, 4, 1, 2⟩
  | 5 => .ldrU ⟨1, 0, 1, 1⟩
  | 6 => .addShift ⟨1, 0, 2, 0, 0, 0⟩
  | 7 => .cbnz ⟨1, 524285, 1⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 9
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 4 then 4 else if i = 5 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x4008b0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xaa0003e1, 0xd2800000, 0xb40000c1, 0xd503201f, 0xb9401022, 0xf9400021, 0x8b020000, 0xb5ffffa1, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end OpenDoor.list_total
end
