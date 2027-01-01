/- Written by tools/open_door/listing.py. Do not edit.
Function stop of the program file with sha256
cbe46fba727f9e47b061cdf01178b7af9dee33f8c567cce94937e3f2cf48163b.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000120  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x10000124  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x10000128  0x36000060  .tbz ⟨0, 0, 3, 0⟩
     3 0x1000012c  0x91019000  .addImm ⟨1, 0, 0, 100, 0⟩
     4 0x10000130  0x97fffff9  .bl 67108857
     5 0x10000134  0xd341fc00  .ubfm ⟨1, 1, 1, 63, 0, 0⟩
     6 0x10000138  0x97fffff6  .bl 67108854
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.LeaveNever
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .tbz ⟨0, 0, 3, 0⟩
  | 3 => .addImm ⟨1, 0, 0, 100, 0⟩
  | 4 => .bl 67108857
  | 5 => .ubfm ⟨1, 1, 1, 63, 0, 0⟩
  | _ => .bl 67108854

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000120, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x910003fd, 0x36000060, 0x91019000, 0x97fffff9, 0xd341fc00, 0x97fffff6] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.LeaveNever
end
