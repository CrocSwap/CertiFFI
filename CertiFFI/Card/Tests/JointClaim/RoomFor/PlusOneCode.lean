/- SPDX-License-Identifier: Apache-2.0 -/
/- Written by tools/open_door/listing.py. Do not edit.
Function plus_one of the program file with sha256
3a23fce1b9f755eb7a1ad1d47c69122f07051020d4de53875d5448cd3cb40bef.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000888  0x91000400  .addImm ⟨1, 0, 0, 1, 0⟩
     1 0x1000088c  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.RoomFor.PlusOne
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .addImm ⟨1, 0, 0, 1, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 2
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (_ : Nat) : Nat := 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000888, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0x91000400, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.RoomFor.PlusOne
end
