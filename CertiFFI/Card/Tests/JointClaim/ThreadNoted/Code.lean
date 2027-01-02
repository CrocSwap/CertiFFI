/- Written by tools/open_door/listing.py. Do not edit.
Function noted of the program file with sha256
f43833cd9d09e391d099e0af3b1c6fd1b53efaced5883732c2a5e89af15495ae.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x400150  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x400154  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x400158  0x9400001a  .bl 26
     3 0x40015c  0xd53bd041  .mrs ⟨1, 3, 13, 0, 2, 1⟩
     4 0x400160  0x91400021  .addImm ⟨1, 1, 1, 0, 1⟩
     5 0x400164  0x91004021  .addImm ⟨1, 1, 1, 16, 0⟩
     6 0x400168  0xb9400020  .ldrU ⟨0, 0, 1, 0⟩
     7 0x40016c  0x11000400  .addImm ⟨0, 0, 0, 1, 0⟩
     8 0x400170  0xb9000020  .strU ⟨0, 0, 1, 0⟩
     9 0x400174  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
    10 0x400178  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.ThreadNoted
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .bl 26
  | 3 => .mrs ⟨1, 3, 13, 0, 2, 1⟩
  | 4 => .addImm ⟨1, 1, 1, 0, 1⟩
  | 5 => .addImm ⟨1, 1, 1, 16, 0⟩
  | 6 => .ldrU ⟨0, 0, 1, 0⟩
  | 7 => .addImm ⟨0, 0, 0, 1, 0⟩
  | 8 => .strU ⟨0, 0, 1, 0⟩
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
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 6 then 4 else if i = 8 then 4 else if i = 9 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x400150, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x910003fd, 0x9400001a, 0xd53bd041, 0x91400021, 0x91004021, 0xb9400020, 0x11000400, 0xb9000020, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.ThreadNoted
end
