/- Written by tools/open_door/listing.py. Do not edit.
Function record_number of the program file with sha256
734ca5cc253a63ba276b9983d275303f88bed465e762237abdd44a298480e9d1.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x7b0  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x7b4  0xaa0003e1  .orr ⟨1, 0, 0, 0, 31, 1⟩
     2 0x7b8  0x2f00e400  .plain 0x2f00e400#32
     3 0x7bc  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     4 0x7c0  0x97fffff8  .bl 67108856
     5 0x7c4  0xf100081f  .subsImm ⟨1, 31, 0, 2, 0⟩
     6 0x7c8  0x54000089  .condBranch ⟨4, 9⟩
     7 0x7cc  0x91000820  .addImm ⟨1, 0, 1, 2, 0⟩
     8 0x7d0  0xd2800001  .movz ⟨1, 0, 0, 1⟩
     9 0x7d4  0x97ffff8b  .bl 67108747
    10 0x7d8  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
    11 0x7dc  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.RecordNumber
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .orr ⟨1, 0, 0, 0, 31, 1⟩
  | 2 => .plain 0x2f00e400#32
  | 3 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 4 => .bl 67108856
  | 5 => .subsImm ⟨1, 31, 0, 2, 0⟩
  | 6 => .condBranch ⟨4, 9⟩
  | 7 => .addImm ⟨1, 0, 1, 2, 0⟩
  | 8 => .movz ⟨1, 0, 0, 1⟩
  | 9 => .bl 67108747
  | 10 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 12
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 10 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x7b0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0xaa0003e1, 0x2f00e400, 0x910003fd, 0x97fffff8, 0xf100081f, 0x54000089, 0x91000820, 0xd2800001, 0x97ffff8b, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x7b0) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.RecordNumber
end
