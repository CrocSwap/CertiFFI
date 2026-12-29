/- Written by tools/open_door/listing.py. Do not edit.
Function copy_text of the program file with sha256
520c81d541bfacfa1af334d463fc461414683e2b284a73c34e6173e049916e5f.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000140  0xa9be7bfd  .stpPre ⟨1, 124, 30, 31, 29⟩
     1 0x10000144  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x10000148  0xa90153f3  .stp ⟨1, 2, 20, 31, 19⟩
     3 0x1000014c  0xaa0003f4  .orr ⟨1, 0, 0, 0, 31, 20⟩
     4 0x10000150  0x94000018  .bl 24
     5 0x10000154  0x91000413  .addImm ⟨1, 19, 0, 1, 0⟩
     6 0x10000158  0xaa1303e0  .orr ⟨1, 0, 19, 0, 31, 0⟩
     7 0x1000015c  0x94000029  .bl 41
     8 0x10000160  0xaa1303e2  .orr ⟨1, 0, 19, 0, 31, 2⟩
     9 0x10000164  0xaa1403e1  .orr ⟨1, 0, 20, 0, 31, 1⟩
    10 0x10000168  0xaa0003f3  .orr ⟨1, 0, 0, 0, 31, 19⟩
    11 0x1000016c  0x9400001d  .bl 29
    12 0x10000170  0xaa1303e0  .orr ⟨1, 0, 19, 0, 31, 0⟩
    13 0x10000174  0xa94153f3  .ldp ⟨1, 2, 20, 31, 19⟩
    14 0x10000178  0xa8c27bfd  .ldpPost ⟨1, 4, 30, 31, 29⟩
    15 0x1000017c  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.CopyUnchecked
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 124, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .orr ⟨1, 0, 0, 0, 31, 20⟩
  | 4 => .bl 24
  | 5 => .addImm ⟨1, 19, 0, 1, 0⟩
  | 6 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 7 => .bl 41
  | 8 => .orr ⟨1, 0, 19, 0, 31, 2⟩
  | 9 => .orr ⟨1, 0, 20, 0, 31, 1⟩
  | 10 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 11 => .bl 29
  | 12 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 13 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 14 => .ldpPost ⟨1, 4, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 16
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 13 then 8 else if i = 14 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000140, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f4, 0x94000018, 0x91000413, 0xaa1303e0, 0x94000029, 0xaa1303e2, 0xaa1403e1, 0xaa0003f3, 0x9400001d, 0xaa1303e0, 0xa94153f3, 0xa8c27bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.CopyUnchecked
end
