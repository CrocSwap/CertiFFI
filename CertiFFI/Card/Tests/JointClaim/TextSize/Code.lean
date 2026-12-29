/- Written by tools/open_door/listing.py. Do not edit.
Function text_size of the program file with sha256
9639cca571ca966a688df14f3981ee4dddcdde5698fbd65ee6003979237b79f4.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x100007f0  0xb40000e0  .cbz ⟨1, 7, 0⟩
     1 0x100007f4  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     2 0x100007f8  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     3 0x100007fc  0x97fffead  .bl 67108525
     4 0x10000800  0x91000400  .addImm ⟨1, 0, 0, 1, 0⟩
     5 0x10000804  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
     6 0x10000808  0xd65f03c0  .ret ⟨30⟩
     7 0x1000080c  0xd2800000  .movz ⟨1, 0, 0, 0⟩
     8 0x10000810  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.TextSize
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨1, 7, 0⟩
  | 1 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 2 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 3 => .bl 67108525
  | 4 => .addImm ⟨1, 0, 0, 1, 0⟩
  | 5 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | 6 => .ret ⟨30⟩
  | 7 => .movz ⟨1, 0, 0, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 9
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 1 then 16 else if i = 5 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x100007f0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xb40000e0, 0xa9bf7bfd, 0x910003fd, 0x97fffead, 0x91000400, 0xa8c17bfd, 0xd65f03c0, 0xd2800000, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.TextSize
end
