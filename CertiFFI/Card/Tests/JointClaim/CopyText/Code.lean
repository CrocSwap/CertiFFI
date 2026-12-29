/- Written by tools/open_door/listing.py. Do not edit.
Function copy_text of the program file with sha256
91360d5b7583db1fc61c2deb70c3957fe7ca8e3300588922a2a692b93a74a06c.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000140  0xa9bd7bfd  .stpPre ⟨1, 122, 30, 31, 29⟩
     1 0x10000144  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x10000148  0xa90153f3  .stp ⟨1, 2, 20, 31, 19⟩
     3 0x1000014c  0xf90013f5  .strU ⟨1, 4, 31, 21⟩
     4 0x10000150  0xaa0003f5  .orr ⟨1, 0, 0, 0, 31, 21⟩
     5 0x10000154  0x9400001b  .bl 27
     6 0x10000158  0x91000414  .addImm ⟨1, 20, 0, 1, 0⟩
     7 0x1000015c  0xaa1403e0  .orr ⟨1, 0, 20, 0, 31, 0⟩
     8 0x10000160  0x9400002c  .bl 44
     9 0x10000164  0xaa0003f3  .orr ⟨1, 0, 0, 0, 31, 19⟩
    10 0x10000168  0xb4000080  .cbz ⟨1, 4, 0⟩
    11 0x1000016c  0xaa1403e2  .orr ⟨1, 0, 20, 0, 31, 2⟩
    12 0x10000170  0xaa1503e1  .orr ⟨1, 0, 21, 0, 31, 1⟩
    13 0x10000174  0x9400001f  .bl 31
    14 0x10000178  0xf94013f5  .ldrU ⟨1, 4, 31, 21⟩
    15 0x1000017c  0xaa1303e0  .orr ⟨1, 0, 19, 0, 31, 0⟩
    16 0x10000180  0xa94153f3  .ldp ⟨1, 2, 20, 31, 19⟩
    17 0x10000184  0xa8c37bfd  .ldpPost ⟨1, 6, 30, 31, 29⟩
    18 0x10000188  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.CopyText
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 122, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .strU ⟨1, 4, 31, 21⟩
  | 4 => .orr ⟨1, 0, 0, 0, 31, 21⟩
  | 5 => .bl 27
  | 6 => .addImm ⟨1, 20, 0, 1, 0⟩
  | 7 => .orr ⟨1, 0, 20, 0, 31, 0⟩
  | 8 => .bl 44
  | 9 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 10 => .cbz ⟨1, 4, 0⟩
  | 11 => .orr ⟨1, 0, 20, 0, 31, 2⟩
  | 12 => .orr ⟨1, 0, 21, 0, 31, 1⟩
  | 13 => .bl 31
  | 14 => .ldrU ⟨1, 4, 31, 21⟩
  | 15 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 16 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 17 => .ldpPost ⟨1, 6, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 19
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 3 then 8 else if i = 14 then 8 else if i = 16 then 8 else if i = 17 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000140, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xf90013f5, 0xaa0003f5, 0x9400001b, 0x91000414, 0xaa1403e0, 0x9400002c, 0xaa0003f3, 0xb4000080, 0xaa1403e2, 0xaa1503e1, 0x9400001f, 0xf94013f5, 0xaa1303e0, 0xa94153f3, 0xa8c37bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.CopyText
end
