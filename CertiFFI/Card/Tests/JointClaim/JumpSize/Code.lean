/- Written by tools/open_door/listing.py. Do not edit.
Function jump_size of the program file with sha256
0278160dff9b8b4b3c75557a32df1fb94636e6e7dfbcac7f4df8b49e16d4a76f.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x100007f0  0xb4000060  .cbz ⟨1, 3, 0⟩
     1 0x100007f4  0x10000090  .adr ⟨0, 4, 16⟩
     2 0x100007f8  0xd61f0200  .br ⟨16⟩
     3 0x100007fc  0xd2800000  .movz ⟨1, 0, 0, 0⟩
     4 0x10000800  0xd65f03c0  .ret ⟨30⟩
     5 0x10000804  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     6 0x10000808  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     7 0x1000080c  0x94000011  .bl 17
     8 0x10000810  0x91000400  .addImm ⟨1, 0, 0, 1, 0⟩
     9 0x10000814  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
    10 0x10000818  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.JumpSize
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨1, 3, 0⟩
  | 1 => .adr ⟨0, 4, 16⟩
  | 2 => .br ⟨16⟩
  | 3 => .movz ⟨1, 0, 0, 0⟩
  | 4 => .ret ⟨30⟩
  | 5 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 6 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 7 => .bl 17
  | 8 => .addImm ⟨1, 0, 0, 1, 0⟩
  | 9 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 11
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 5 then 16 else if i = 9 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x100007f0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xb4000060, 0x10000090, 0xd61f0200, 0xd2800000, 0xd65f03c0, 0xa9bf7bfd, 0x910003fd, 0x94000011, 0x91000400, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.JumpSize
end
