/- Written by tools/open_door/listing.py. Do not edit.
Function half of the program file with sha256
0c8f2a091c83af5c5a7d38f3bfb24fb722c295b1515c301f81300b8053ac3036.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x100000c0  0x37000060  .tbnz ⟨0, 0, 3, 0⟩
     1 0x100000c4  0xd341fc00  .ubfm ⟨1, 1, 1, 63, 0, 0⟩
     2 0x100000c8  0xd65f03c0  .ret ⟨30⟩
     3 0x100000cc  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     4 0x100000d0  0x91019000  .addImm ⟨1, 0, 0, 100, 0⟩
     5 0x100000d4  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     6 0x100000d8  0x97fffff6  .bl 67108854
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.LeaveCall
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .tbnz ⟨0, 0, 3, 0⟩
  | 1 => .ubfm ⟨1, 1, 1, 63, 0, 0⟩
  | 2 => .ret ⟨30⟩
  | 3 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 4 => .addImm ⟨1, 0, 0, 100, 0⟩
  | 5 => .addImm ⟨1, 29, 31, 0, 0⟩
  | _ => .bl 67108854

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 7
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 3 then 16 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x100000c0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0x37000060, 0xd341fc00, 0xd65f03c0, 0xa9bf7bfd, 0x91019000, 0x910003fd, 0x97fffff6] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.LeaveCall
end
