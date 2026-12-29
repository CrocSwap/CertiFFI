/- Written by tools/open_door/listing.py. Do not edit.
Function drop_pair of the program file with sha256
91360d5b7583db1fc61c2deb70c3957fe7ca8e3300588922a2a692b93a74a06c.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10000190  0xa9be7bfd  .stpPre ⟨1, 124, 30, 31, 29⟩
     1 0x10000194  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x10000198  0xf9000bf3  .strU ⟨1, 2, 31, 19⟩
     3 0x1000019c  0xaa0003f3  .orr ⟨1, 0, 0, 0, 31, 19⟩
     4 0x100001a0  0xf9400000  .ldrU ⟨1, 0, 0, 0⟩
     5 0x100001a4  0x9400002f  .bl 47
     6 0x100001a8  0xaa1303e0  .orr ⟨1, 0, 19, 0, 31, 0⟩
     7 0x100001ac  0x9400002d  .bl 45
     8 0x100001b0  0xf9400bf3  .ldrU ⟨1, 2, 31, 19⟩
     9 0x100001b4  0xa8c27bfd  .ldpPost ⟨1, 4, 30, 31, 29⟩
    10 0x100001b8  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.DropPair
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 124, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .strU ⟨1, 2, 31, 19⟩
  | 3 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 4 => .ldrU ⟨1, 0, 0, 0⟩
  | 5 => .bl 47
  | 6 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 7 => .bl 45
  | 8 => .ldrU ⟨1, 2, 31, 19⟩
  | 9 => .ldpPost ⟨1, 4, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 11
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 4 then 8 else if i = 8 then 8 else if i = 9 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x10000190, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xf9000bf3, 0xaa0003f3, 0xf9400000, 0x9400002f, 0xaa1303e0, 0x9400002d, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.DropPair
end
