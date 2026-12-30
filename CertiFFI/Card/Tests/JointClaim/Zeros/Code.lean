/- Written by tools/open_door/listing.py. Do not edit.
Function zeros of the program file with sha256
1ae71e35623902ad9618ab715da5bda2b1651a3b674aedccc41cfdc712e0271e.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x100007f0  0xb40002e1  .cbz ⟨1, 23, 1⟩
     1 0x100007f4  0xaa0003e3  .orr ⟨1, 0, 0, 0, 31, 3⟩
     2 0x100007f8  0xd2800000  .movz ⟨1, 0, 0, 0⟩
     3 0x100007fc  0x8b011065  .addShift ⟨1, 0, 1, 4, 3, 5⟩
     4 0x10000800  0x14000004  .jump 4
     5 0x10000804  0x91004063  .addImm ⟨1, 3, 3, 16, 0⟩
     6 0x10000808  0xeb05007f  .subsShift ⟨1, 0, 5, 0, 3, 31⟩
     7 0x1000080c  0x540001e0  .condBranch ⟨15, 0⟩
     8 0x10000810  0xb9400c61  .ldrU ⟨0, 3, 3, 1⟩
     9 0x10000814  0x35ffff81  .cbnz ⟨0, 524284, 1⟩
    10 0x10000818  0xb9400864  .ldrU ⟨0, 2, 3, 4⟩
    11 0x1000081c  0x34ffff44  .cbz ⟨0, 524282, 4⟩
    12 0x10000820  0xf9400061  .ldrU ⟨1, 0, 3, 1⟩
    13 0x10000824  0x8b244024  .addExtend ⟨1, 4, 2, 0, 1, 4⟩
    14 0x10000828  0x38401422  .ldrbPost ⟨1, 1, 2⟩
    15 0x1000082c  0x7100005f  .subsImm ⟨0, 31, 2, 0, 0⟩
    16 0x10000830  0x9a801400  .csinc ⟨1, 0, 1, 0, 0⟩
    17 0x10000834  0xeb01009f  .subsShift ⟨1, 0, 1, 0, 4, 31⟩
    18 0x10000838  0x54ffff81  .condBranch ⟨524284, 1⟩
    19 0x1000083c  0x91004063  .addImm ⟨1, 3, 3, 16, 0⟩
    20 0x10000840  0xeb05007f  .subsShift ⟨1, 0, 5, 0, 3, 31⟩
    21 0x10000844  0x54fffe61  .condBranch ⟨524275, 1⟩
    22 0x10000848  0xd65f03c0  .ret ⟨30⟩
    23 0x1000084c  0xd2800000  .movz ⟨1, 0, 0, 0⟩
    24 0x10000850  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Zeros
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨1, 23, 1⟩
  | 1 => .orr ⟨1, 0, 0, 0, 31, 3⟩
  | 2 => .movz ⟨1, 0, 0, 0⟩
  | 3 => .addShift ⟨1, 0, 1, 4, 3, 5⟩
  | 4 => .jump 4
  | 5 => .addImm ⟨1, 3, 3, 16, 0⟩
  | 6 => .subsShift ⟨1, 0, 5, 0, 3, 31⟩
  | 7 => .condBranch ⟨15, 0⟩
  | 8 => .ldrU ⟨0, 3, 3, 1⟩
  | 9 => .cbnz ⟨0, 524284, 1⟩
  | 10 => .ldrU ⟨0, 2, 3, 4⟩
  | 11 => .cbz ⟨0, 524282, 4⟩
  | 12 => .ldrU ⟨1, 0, 3, 1⟩
  | 13 => .addExtend ⟨1, 4, 2, 0, 1, 4⟩
  | 14 => .ldrbPost ⟨1, 1, 2⟩
  | 15 => .subsImm ⟨0, 31, 2, 0, 0⟩
  | 16 => .csinc ⟨1, 0, 1, 0, 0⟩
  | 17 => .subsShift ⟨1, 0, 1, 0, 4, 31⟩
  | 18 => .condBranch ⟨524284, 1⟩
  | 19 => .addImm ⟨1, 3, 3, 16, 0⟩
  | 20 => .subsShift ⟨1, 0, 5, 0, 3, 31⟩
  | 21 => .condBranch ⟨524275, 1⟩
  | 22 => .ret ⟨30⟩
  | 23 => .movz ⟨1, 0, 0, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 25
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 8 then 4 else if i = 10 then 4 else if i = 12 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x100007f0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xb40002e1, 0xaa0003e3, 0xd2800000, 0x8b011065, 0x14000004, 0x91004063, 0xeb05007f, 0x540001e0, 0xb9400c61, 0x35ffff81, 0xb9400864, 0x34ffff44, 0xf9400061, 0x8b244024, 0x38401422, 0x7100005f, 0x9a801400, 0xeb01009f, 0x54ffff81, 0x91004063, 0xeb05007f, 0x54fffe61, 0xd65f03c0, 0xd2800000, 0xd65f03c0] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.Zeros
end
