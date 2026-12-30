/- Written by tools/open_door/listing.py. Do not edit.
Function two of the program file with sha256
741bf2890d8664f3f2e601ab4a70fe822623cf771508c5f40e36f4c1cc98e636.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000000  0xa9be7bfd  .stpPre ⟨1, 124, 30, 31, 29⟩
     1 0x10000004  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x10000008  0xa90153f3  .stp ⟨1, 2, 20, 31, 19⟩
     3 0x1000000c  0xaa0003f4  .orr ⟨1, 0, 0, 0, 31, 20⟩
     4 0x10000010  0x9400000c  .bl 12
     5 0x10000014  0xb4000140  .cbz ⟨1, 10, 0⟩
     6 0x10000018  0xaa0003f3  .orr ⟨1, 0, 0, 0, 31, 19⟩
     7 0x1000001c  0xaa1403e0  .orr ⟨1, 0, 20, 0, 31, 0⟩
     8 0x10000020  0x94000008  .bl 8
     9 0x10000024  0xb40000c0  .cbz ⟨1, 6, 0⟩
    10 0x10000028  0x94000012  .bl 18
    11 0x1000002c  0xaa1303e0  .orr ⟨1, 0, 19, 0, 31, 0⟩
    12 0x10000030  0xa94153f3  .ldp ⟨1, 2, 20, 31, 19⟩
    13 0x10000034  0xa8c27bfd  .ldpPost ⟨1, 4, 30, 31, 29⟩
    14 0x10000038  0xd65f03c0  .ret ⟨30⟩
    15 0x1000003c  0x94000009  .bl 9
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.JointClaim.TwoBlocks
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 124, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .orr ⟨1, 0, 0, 0, 31, 20⟩
  | 4 => .bl 12
  | 5 => .cbz ⟨1, 10, 0⟩
  | 6 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 7 => .orr ⟨1, 0, 20, 0, 31, 0⟩
  | 8 => .bl 8
  | 9 => .cbz ⟨1, 6, 0⟩
  | 10 => .bl 18
  | 11 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 12 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 13 => .ldpPost ⟨1, 4, 30, 31, 29⟩
  | 14 => .ret ⟨30⟩
  | _ => .bl 9

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 16
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 12 then 8 else if i = 13 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000000, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f4, 0x9400000c, 0xb4000140, 0xaa0003f3, 0xaa1403e0, 0x94000008, 0xb40000c0, 0x94000012, 0xaa1303e0, 0xa94153f3, 0xa8c27bfd, 0xd65f03c0, 0x94000009] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.JointClaim.TwoBlocks
end
