/- Written by tools/open_door/listing.py. Do not edit.
Function drop_pair of the program file with sha256
2c46ce688db25f5ed6e44b14a401da002cf5394811739cb1f463145778dd481e.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x5f0  0xa9be7bfd  .stpPre ⟨1, 124, 30, 31, 29⟩
     1 0x5f4  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x5f8  0xf9000bf3  .strU ⟨1, 2, 31, 19⟩
     3 0x5fc  0xaa0003f3  .orr ⟨1, 0, 0, 0, 31, 19⟩
     4 0x600  0xf9400000  .ldrU ⟨1, 0, 0, 0⟩
     5 0x604  0x97ffffbb  .bl 67108795
     6 0x608  0xaa1303e0  .orr ⟨1, 0, 19, 0, 31, 0⟩
     7 0x60c  0x97ffffb9  .bl 67108793
     8 0x610  0xf9400bf3  .ldrU ⟨1, 2, 31, 19⟩
     9 0x614  0xa8c27bfd  .ldpPost ⟨1, 4, 30, 31, 29⟩
    10 0x618  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.DropPairStub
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
  | 5 => .bl 67108795
  | 6 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 7 => .bl 67108793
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

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x5f0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xf9000bf3, 0xaa0003f3, 0xf9400000, 0x97ffffbb, 0xaa1303e0, 0x97ffffb9, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x5f0) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.DropPairStub
end
