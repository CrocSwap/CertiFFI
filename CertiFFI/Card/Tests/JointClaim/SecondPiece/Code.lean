/- Written by tools/open_door/listing.py. Do not edit.
Function second_piece of the program file with sha256
76ee57e00b0afa974b3b445e3ff43c30b4e67698137d058575fb1ea014db8e03.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000830  0x3900003f  .strbU ⟨0, 1, 31⟩
     1 0x10000834  0xf9400c02  .ldrU ⟨1, 3, 0, 2⟩
     2 0x10000838  0xb4000082  .cbz ⟨1, 4, 2⟩
     3 0x1000083c  0xf9400800  .ldrU ⟨1, 2, 0, 0⟩
     4 0x10000840  0x39400000  .ldrbU ⟨0, 0, 0⟩
     5 0x10000844  0x39000020  .strbU ⟨0, 1, 0⟩
     6 0x10000848  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.SecondPiece
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .strbU ⟨0, 1, 31⟩
  | 1 => .ldrU ⟨1, 3, 0, 2⟩
  | 2 => .cbz ⟨1, 4, 2⟩
  | 3 => .ldrU ⟨1, 2, 0, 0⟩
  | 4 => .ldrbU ⟨0, 0, 0⟩
  | 5 => .strbU ⟨0, 1, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 1 then 8 else if i = 3 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000830, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0x3900003f, 0xf9400c02, 0xb4000082, 0xf9400800, 0x39400000, 0x39000020, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.SecondPiece
end
