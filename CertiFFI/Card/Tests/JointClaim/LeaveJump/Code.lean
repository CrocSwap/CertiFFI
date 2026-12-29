/- Written by tools/open_door/listing.py. Do not edit.
Function next of the program file with sha256
0c8f2a091c83af5c5a7d38f3bfb24fb722c295b1515c301f81300b8053ac3036.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x100000e0  0xf100241f  .subsImm ⟨1, 31, 0, 9, 0⟩
     1 0x100000e4  0x54000068  .condBranch ⟨3, 8⟩
     2 0x100000e8  0x91000400  .addImm ⟨1, 0, 0, 1, 0⟩
     3 0x100000ec  0xd65f03c0  .ret ⟨30⟩
     4 0x100000f0  0x17fffff1  .jump 67108849
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.LeaveJump
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .subsImm ⟨1, 31, 0, 9, 0⟩
  | 1 => .condBranch ⟨3, 8⟩
  | 2 => .addImm ⟨1, 0, 0, 1, 0⟩
  | 3 => .ret ⟨30⟩
  | _ => .jump 67108849

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 5
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (_ : Nat) : Nat := 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x100000e0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xf100241f, 0x54000068, 0x91000400, 0xd65f03c0, 0x17fffff1] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.LeaveJump
end
