/- Written by tools/open_door/listing.py. Do not edit.
Function two_ways of the program file with sha256
8a27480b502a74db854c616b3c79272b3c3b31754e144e0d985bcc08cef01d05.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x100007f0  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x100007f4  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x100007f8  0x52800020  .movz ⟨0, 0, 1, 0⟩
     3 0x100007fc  0x94000011  .bl 17
     4 0x10000800  0x52800040  .movz ⟨0, 0, 2, 0⟩
     5 0x10000804  0x9400000f  .bl 15
     6 0x10000808  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
     7 0x1000080c  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.TwoWays
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .movz ⟨0, 0, 1, 0⟩
  | 3 => .bl 17
  | 4 => .movz ⟨0, 0, 2, 0⟩
  | 5 => .bl 15
  | 6 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 8
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 6 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x100007f0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x910003fd, 0x52800020, 0x94000011, 0x52800040, 0x9400000f, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.TwoWays
end
