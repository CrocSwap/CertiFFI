/- Written by tools/open_door/listing.py. Do not edit.
Function tally of the program file with sha256
35ba42d820c532d8840bdc0a439d817592921be3adf8a918a973d3335040f896.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000110  0xaa0003e2  .orr ⟨1, 0, 0, 0, 31, 2⟩
     1 0x10000114  0xd2800000  .movz ⟨1, 0, 0, 0⟩
     2 0x10000118  0xeb01005f  .subsShift ⟨1, 0, 1, 0, 2, 31⟩
     3 0x1000011c  0x540000a2  .condBranch ⟨5, 2⟩
     4 0x10000120  0xf8408443  .ldrPost ⟨1, 8, 2, 3⟩
     5 0x10000124  0x8b030000  .addShift ⟨1, 0, 3, 0, 0, 0⟩
     6 0x10000128  0xeb02003f  .subsShift ⟨1, 0, 2, 0, 1, 31⟩
     7 0x1000012c  0x54ffffa8  .condBranch ⟨524285, 8⟩
     8 0x10000130  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace OpenDoor.tally
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .orr ⟨1, 0, 0, 0, 31, 2⟩
  | 1 => .movz ⟨1, 0, 0, 0⟩
  | 2 => .subsShift ⟨1, 0, 1, 0, 2, 31⟩
  | 3 => .condBranch ⟨5, 2⟩
  | 4 => .ldrPost ⟨1, 8, 2, 3⟩
  | 5 => .addShift ⟨1, 0, 3, 0, 0, 0⟩
  | 6 => .subsShift ⟨1, 0, 2, 0, 1, 31⟩
  | 7 => .condBranch ⟨524285, 8⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 9
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 4 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000110, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xaa0003e2, 0xd2800000, 0xeb01005f, 0x540000a2, 0xf8408443, 0x8b030000, 0xeb02003f, 0x54ffffa8, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end OpenDoor.tally
end
