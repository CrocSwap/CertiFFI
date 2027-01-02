/- Written by tools/open_door/listing.py. Do not edit.
Function next of the program file with sha256
302d34bc8152cb2555910cfb6558fd7afe13a0120fddbbcf56b36227ea8be8c5.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x4000b0  0xb9400001  .ldrU ⟨0, 0, 0, 1⟩
     1 0x4000b4  0xaa0003e2  .orr ⟨1, 0, 0, 0, 31, 2⟩
     2 0x4000b8  0x12b00003  .movn ⟨0, 1, 32768, 3⟩
     3 0x4000bc  0x6b03003f  .subsShift ⟨0, 0, 3, 0, 1, 31⟩
     4 0x4000c0  0x54000080  .condBranch ⟨4, 0⟩
     5 0x4000c4  0x11000420  .addImm ⟨0, 0, 1, 1, 0⟩
     6 0x4000c8  0xb9000040  .strU ⟨0, 0, 2, 0⟩
     7 0x4000cc  0xd65f03c0  .ret ⟨30⟩
     8 0x4000d0  0xd4207d00  .more (.brk ⟨1000⟩)
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.TrapNext
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .ldrU ⟨0, 0, 0, 1⟩
  | 1 => .orr ⟨1, 0, 0, 0, 31, 2⟩
  | 2 => .movn ⟨0, 1, 32768, 3⟩
  | 3 => .subsShift ⟨0, 0, 3, 0, 1, 31⟩
  | 4 => .condBranch ⟨4, 0⟩
  | 5 => .addImm ⟨0, 0, 1, 1, 0⟩
  | 6 => .strU ⟨0, 0, 2, 0⟩
  | 7 => .ret ⟨30⟩
  | _ => .more (.brk ⟨1000⟩)

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 9
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 4 else if i = 6 then 4 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x4000b0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xb9400001, 0xaa0003e2, 0x12b00003, 0x6b03003f, 0x54000080, 0x11000420, 0xb9000040, 0xd65f03c0, 0xd4207d00] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.TrapNext
end
