/- Written by tools/open_door/listing.py. Do not edit.
Function same_text of the program file with sha256
287546e0b304750f4aa36be88c443ae9266e0a5256e8786be424f69481a9fd94.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x400870  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x400874  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x400878  0x94002252  .bl 8786
     3 0x40087c  0x7100001f  .subsImm ⟨0, 31, 0, 0, 0⟩
     4 0x400880  0x1a9f17e0  .csinc ⟨0, 31, 1, 31, 0⟩
     5 0x400884  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
     6 0x400888  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.SameText
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .bl 8786
  | 3 => .subsImm ⟨0, 31, 0, 0, 0⟩
  | 4 => .csinc ⟨0, 31, 1, 31, 0⟩
  | 5 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 5 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x400870, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x910003fd, 0x94002252, 0x7100001f, 0x1a9f17e0, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.SameText
end
