/- SPDX-License-Identifier: Apache-2.0 -/
/- Written by tools/open_door/listing.py. Do not edit.
Function size of the program file with sha256
3a23fce1b9f755eb7a1ad1d47c69122f07051020d4de53875d5448cd3cb40bef.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000860  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x10000864  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x10000868  0x9400000a  .bl 10
     3 0x1000086c  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
     4 0x10000870  0x14000006  .jump 6
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.RoomFor.Size
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .bl 10
  | 3 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .jump 6

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 5
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 3 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000860, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x910003fd, 0x9400000a, 0xa8c17bfd, 0x14000006] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.RoomFor.Size
end
