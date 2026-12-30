/- Written by tools/open_door/listing.py. Do not edit.
Function adds of the program file with sha256
38f34cd5986d59e2f8000018c4d6d68344d0ac4a5e73286ab905655ab6a31f66.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x594  0xa9bd7bfd  .stpPre ⟨1, 122, 30, 31, 29⟩
     1 0x598  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x59c  0xa90153f3  .stp ⟨1, 2, 20, 31, 19⟩
     3 0x5a0  0xd1000413  .subImm ⟨1, 19, 0, 1, 0⟩
     4 0x5a4  0xf1001e7f  .subsImm ⟨1, 31, 19, 7, 0⟩
     5 0x5a8  0x540000a9  .condBranch ⟨5, 9⟩
     6 0x5ac  0xa94153f3  .ldp ⟨1, 2, 20, 31, 19⟩
     7 0x5b0  0xd2800000  .movz ⟨1, 0, 0, 0⟩
     8 0x5b4  0xa8c37bfd  .ldpPost ⟨1, 6, 30, 31, 29⟩
     9 0x5b8  0xd65f03c0  .ret ⟨30⟩
    10 0x5bc  0x9100a3f4  .addImm ⟨1, 20, 31, 40, 0⟩
    11 0x5c0  0x2a0103e2  .orr ⟨0, 0, 1, 0, 31, 2⟩
    12 0x5c4  0xaa0003e1  .orr ⟨1, 0, 0, 0, 31, 1⟩
    13 0x5c8  0xaa1403e0  .orr ⟨1, 0, 20, 0, 31, 0⟩
    14 0x5cc  0xf90017ff  .strU ⟨1, 5, 31, 31⟩
    15 0x5d0  0x97ffffe4  .bl 67108836
    16 0x5d4  0x38736a81  .ldrbReg ⟨19, 3, 0, 20, 1⟩
    17 0x5d8  0x3940a3e0  .ldrbU ⟨40, 31, 0⟩
    18 0x5dc  0xa94153f3  .ldp ⟨1, 2, 20, 31, 19⟩
    19 0x5e0  0x8b010000  .addShift ⟨1, 0, 1, 0, 0, 0⟩
    20 0x5e4  0xa8c37bfd  .ldpPost ⟨1, 6, 30, 31, 29⟩
    21 0x5e8  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 122, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .subImm ⟨1, 19, 0, 1, 0⟩
  | 4 => .subsImm ⟨1, 31, 19, 7, 0⟩
  | 5 => .condBranch ⟨5, 9⟩
  | 6 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 7 => .movz ⟨1, 0, 0, 0⟩
  | 8 => .ldpPost ⟨1, 6, 30, 31, 29⟩
  | 9 => .ret ⟨30⟩
  | 10 => .addImm ⟨1, 20, 31, 40, 0⟩
  | 11 => .orr ⟨0, 0, 1, 0, 31, 2⟩
  | 12 => .orr ⟨1, 0, 0, 0, 31, 1⟩
  | 13 => .orr ⟨1, 0, 20, 0, 31, 0⟩
  | 14 => .strU ⟨1, 5, 31, 31⟩
  | 15 => .bl 67108836
  | 16 => .ldrbReg ⟨19, 3, 0, 20, 1⟩
  | 17 => .ldrbU ⟨40, 31, 0⟩
  | 18 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 19 => .addShift ⟨1, 0, 1, 0, 0, 0⟩
  | 20 => .ldpPost ⟨1, 6, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 22
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 6 then 8 else if i = 8 then 8 else if i = 14 then 8 else if i = 18 then 8 else if i = 20 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x594, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xd1000413, 0xf1001e7f, 0x540000a9, 0xa94153f3, 0xd2800000, 0xa8c37bfd, 0xd65f03c0, 0x9100a3f4, 0x2a0103e2, 0xaa0003e1, 0xaa1403e0, 0xf90017ff, 0x97ffffe4, 0x38736a81, 0x3940a3e0, 0xa94153f3, 0x8b010000, 0xa8c37bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x594) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.Adds
end
