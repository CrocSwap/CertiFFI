/- Written by tools/open_door/listing.py. Do not edit.
Function answer41 of the program file with sha256
f8aadbf9d6f236f9b2a213b7ad5cc074158427b7c6d723cb586537cf5d52ffef.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000950  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x10000954  0xd2800200  .movz ⟨1, 0, 16, 0⟩
     2 0x10000958  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     3 0x1000095c  0x97ffffd5  .bl 67108821
     4 0x10000960  0xd2800520  .movz ⟨1, 0, 41, 0⟩
     5 0x10000964  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
     6 0x10000968  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Answer41
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .movz ⟨1, 0, 16, 0⟩
  | 2 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 3 => .bl 67108821
  | 4 => .movz ⟨1, 0, 41, 0⟩
  | 5 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 5 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000950, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0xd2800200, 0x910003fd, 0x97ffffd5, 0xd2800520, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.Answer41
end
