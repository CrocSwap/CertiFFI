/- Written by tools/open_door/listing.py. Do not edit.
Function forget of the program file with sha256
17fb6505385598c887adb2a7b07c8d9fdb973d86281f16db595dc03cef8a7528.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x400af0  0xf9400002  .ldrU ⟨1, 0, 0, 2⟩
     1 0x400af4  0xb4000262  .cbz ⟨1, 19, 2⟩
     2 0x400af8  0xaa0003e4  .orr ⟨1, 0, 0, 0, 31, 4⟩
     3 0x400afc  0x14000002  .jump 2
     4 0x400b00  0xb4000202  .cbz ⟨1, 16, 2⟩
     5 0x400b04  0xaa0203e0  .orr ⟨1, 0, 2, 0, 31, 0⟩
     6 0x400b08  0xa9408c42  .ldp ⟨1, 1, 3, 2, 2⟩
     7 0x400b0c  0xeb01007f  .subsShift ⟨1, 0, 1, 0, 3, 31⟩
     8 0x400b10  0x54ffff81  .condBranch ⟨524284, 1⟩
     9 0x400b14  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
    10 0x400b18  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
    11 0x400b1c  0xf9400001  .ldrU ⟨1, 0, 0, 1⟩
    12 0x400b20  0xb4000141  .cbz ⟨1, 10, 1⟩
    13 0x400b24  0xf9000422  .strU ⟨1, 1, 1, 2⟩
    14 0x400b28  0xb4000142  .cbz ⟨1, 10, 2⟩
    15 0x400b2c  0xf9000041  .strU ⟨1, 0, 2, 1⟩
    16 0x400b30  0x94001a98  .bl 6808
    17 0x400b34  0x52800020  .movz ⟨0, 0, 1, 0⟩
    18 0x400b38  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
    19 0x400b3c  0xd65f03c0  .ret ⟨30⟩
    20 0x400b40  0x52800000  .movz ⟨0, 0, 0, 0⟩
    21 0x400b44  0xd65f03c0  .ret ⟨30⟩
    22 0x400b48  0xf9000082  .strU ⟨1, 0, 4, 2⟩
    23 0x400b4c  0xb5ffff02  .cbnz ⟨1, 524280, 2⟩
    24 0x400b50  0xf9000481  .strU ⟨1, 1, 4, 1⟩
    25 0x400b54  0x94001a8f  .bl 6799
    26 0x400b58  0x52800020  .movz ⟨0, 0, 1, 0⟩
    27 0x400b5c  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
    28 0x400b60  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .ldrU ⟨1, 0, 0, 2⟩
  | 1 => .cbz ⟨1, 19, 2⟩
  | 2 => .orr ⟨1, 0, 0, 0, 31, 4⟩
  | 3 => .jump 2
  | 4 => .cbz ⟨1, 16, 2⟩
  | 5 => .orr ⟨1, 0, 2, 0, 31, 0⟩
  | 6 => .ldp ⟨1, 1, 3, 2, 2⟩
  | 7 => .subsShift ⟨1, 0, 1, 0, 3, 31⟩
  | 8 => .condBranch ⟨524284, 1⟩
  | 9 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 10 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 11 => .ldrU ⟨1, 0, 0, 1⟩
  | 12 => .cbz ⟨1, 10, 1⟩
  | 13 => .strU ⟨1, 1, 1, 2⟩
  | 14 => .cbz ⟨1, 10, 2⟩
  | 15 => .strU ⟨1, 0, 2, 1⟩
  | 16 => .bl 6808
  | 17 => .movz ⟨0, 0, 1, 0⟩
  | 18 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | 19 => .ret ⟨30⟩
  | 20 => .movz ⟨0, 0, 0, 0⟩
  | 21 => .ret ⟨30⟩
  | 22 => .strU ⟨1, 0, 4, 2⟩
  | 23 => .cbnz ⟨1, 524280, 2⟩
  | 24 => .strU ⟨1, 1, 4, 1⟩
  | 25 => .bl 6799
  | 26 => .movz ⟨0, 0, 1, 0⟩
  | 27 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 29
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 8 else if i = 6 then 8 else if i = 9 then 16 else if i = 11 then 8 else if i = 13 then 8 else if i = 15 then 8 else if i = 18 then 8 else if i = 22 then 8 else if i = 24 then 8 else if i = 27 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x400af0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xf9400002, 0xb4000262, 0xaa0003e4, 0x14000002, 0xb4000202, 0xaa0203e0, 0xa9408c42, 0xeb01007f, 0x54ffff81, 0xa9bf7bfd, 0x910003fd, 0xf9400001, 0xb4000141, 0xf9000422, 0xb4000142, 0xf9000041, 0x94001a98, 0x52800020, 0xa8c17bfd, 0xd65f03c0, 0x52800000, 0xd65f03c0, 0xf9000082, 0xb5ffff02, 0xf9000481, 0x94001a8f, 0x52800020, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.Forget
end
