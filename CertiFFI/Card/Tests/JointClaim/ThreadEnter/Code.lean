/- Written by tools/open_door/listing.py. Do not edit.
Function enter of the program file with sha256
947e0cf88a56e1f88f5efc9da2caba4039b1cebbacb3959971798d3ccc178183.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x4000f0  0xd53bd041  .mrs ⟨1, 3, 13, 0, 2, 1⟩
     1 0x4000f4  0x91400021  .addImm ⟨1, 1, 1, 0, 1⟩
     2 0x4000f8  0x91004021  .addImm ⟨1, 1, 1, 16, 0⟩
     3 0x4000fc  0xb9400020  .ldrU ⟨0, 0, 1, 0⟩
     4 0x400100  0x11000400  .addImm ⟨0, 0, 0, 1, 0⟩
     5 0x400104  0xb9000020  .strU ⟨0, 0, 1, 0⟩
     6 0x400108  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.ThreadEnter
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .mrs ⟨1, 3, 13, 0, 2, 1⟩
  | 1 => .addImm ⟨1, 1, 1, 0, 1⟩
  | 2 => .addImm ⟨1, 1, 1, 16, 0⟩
  | 3 => .ldrU ⟨0, 0, 1, 0⟩
  | 4 => .addImm ⟨0, 0, 0, 1, 0⟩
  | 5 => .strU ⟨0, 0, 1, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 3 then 4 else if i = 5 then 4 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x4000f0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xd53bd041, 0x91400021, 0x91004021, 0xb9400020, 0x11000400, 0xb9000020, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.ThreadEnter
end
