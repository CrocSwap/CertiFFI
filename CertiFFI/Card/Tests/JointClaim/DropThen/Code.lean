/- Written by tools/open_door/listing.py. Do not edit.
Function drop_then of the program file with sha256
b467f231ece3c94a79be64f4ad7056483b2cd8d9726bfecdb07368597ab39c00.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000100  0xa9be7bfd  .stpPre ⟨1, 124, 30, 31, 29⟩
     1 0x10000104  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x10000108  0xa90153f3  .stp ⟨1, 2, 20, 31, 19⟩
     3 0x1000010c  0xaa0203f4  .orr ⟨1, 0, 2, 0, 31, 20⟩
     4 0x10000110  0xaa0103f3  .orr ⟨1, 0, 1, 0, 31, 19⟩
     5 0x10000114  0x9400002f  .bl 47
     6 0x10000118  0xaa1403e0  .orr ⟨1, 0, 20, 0, 31, 0⟩
     7 0x1000011c  0xd63f0260  .blr ⟨19⟩
     8 0x10000120  0xa94153f3  .ldp ⟨1, 2, 20, 31, 19⟩
     9 0x10000124  0xa8c27bfd  .ldpPost ⟨1, 4, 30, 31, 29⟩
    10 0x10000128  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.DropThen
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 124, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .orr ⟨1, 0, 2, 0, 31, 20⟩
  | 4 => .orr ⟨1, 0, 1, 0, 31, 19⟩
  | 5 => .bl 47
  | 6 => .orr ⟨1, 0, 20, 0, 31, 0⟩
  | 7 => .blr ⟨19⟩
  | 8 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 9 => .ldpPost ⟨1, 4, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 11
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 8 then 8 else if i = 9 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000100, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0203f4, 0xaa0103f3, 0x9400002f, 0xaa1403e0, 0xd63f0260, 0xa94153f3, 0xa8c27bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.DropThen
end
