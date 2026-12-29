/- Written by tools/open_door/listing.py. Do not edit.
Function last_pair of the program file with sha256
99eca4b164903defe3a2eec7f3c1ac6bab3b6b67a7c67afaf52acc661e46d3c9.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x770  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x774  0xaa0003e1  .orr ⟨1, 0, 0, 0, 31, 1⟩
     2 0x778  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     3 0x77c  0x97fffff9  .bl 67108857
     4 0x780  0xf1000c1f  .subsImm ⟨1, 31, 0, 3, 0⟩
     5 0x784  0x540000a9  .condBranch ⟨5, 9⟩
     6 0x788  0x8b000020  .addShift ⟨1, 0, 0, 0, 1, 0⟩
     7 0x78c  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
     8 0x790  0x785fe000  .ldurh ⟨510, 0, 0⟩
     9 0x794  0xd65f03c0  .ret ⟨30⟩
    10 0x798  0xd2800000  .movz ⟨1, 0, 0, 0⟩
    11 0x79c  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
    12 0x7a0  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.LastPair
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .orr ⟨1, 0, 0, 0, 31, 1⟩
  | 2 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 3 => .bl 67108857
  | 4 => .subsImm ⟨1, 31, 0, 3, 0⟩
  | 5 => .condBranch ⟨5, 9⟩
  | 6 => .addShift ⟨1, 0, 0, 0, 1, 0⟩
  | 7 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | 8 => .ldurh ⟨510, 0, 0⟩
  | 9 => .ret ⟨30⟩
  | 10 => .movz ⟨1, 0, 0, 0⟩
  | 11 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 13
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 7 then 8 else if i = 11 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x770, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0xaa0003e1, 0x910003fd, 0x97fffff9, 0xf1000c1f, 0x540000a9, 0x8b000020, 0xa8c17bfd, 0x785fe000, 0xd65f03c0, 0xd2800000, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

/-- Nothing is said about the alignment of the loads and stores at the instructions [8]. Every other access has the
alignment of the library, so `code.aligned` does not hold. -/
theorem aligned_except : ((List.range listing.count).all fun i =>
    if i ∈ [8] then width i == 1 else width i == Claim.align (ops i)) = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x770) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.LastPair
end
