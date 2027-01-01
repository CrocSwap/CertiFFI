/- Written by tools/open_door/listing.py. Do not edit.
Function say of the program file with sha256
48451be3f3cc2c1877fb21510c2f977a1c6b555162b3869709d4c4990278506d.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x870  0xf00000e4  .adrp ⟨3, 7, 4⟩
     1 0x874  0xf947e884  .ldrU ⟨1, 506, 4, 4⟩
     2 0x878  0x2a0003e3  .orr ⟨0, 0, 0, 0, 31, 3⟩
     3 0x87c  0x90000002  .adrp ⟨0, 0, 2⟩
     4 0x880  0x52800041  .movz ⟨0, 0, 2, 1⟩
     5 0x884  0x91256042  .addImm ⟨1, 2, 2, 2392, 0⟩
     6 0x888  0xf9400080  .ldrU ⟨1, 0, 4, 0⟩
     7 0x88c  0x17ffffb5  .jump 67108789
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Stderr.Say
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨3, 7, 4⟩
  | 1 => .ldrU ⟨1, 506, 4, 4⟩
  | 2 => .orr ⟨0, 0, 0, 0, 31, 3⟩
  | 3 => .adrp ⟨0, 0, 2⟩
  | 4 => .movz ⟨0, 0, 2, 1⟩
  | 5 => .addImm ⟨1, 2, 2, 2392, 0⟩
  | 6 => .ldrU ⟨1, 0, 4, 0⟩
  | _ => .jump 67108789

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 8
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 1 then 8 else if i = 6 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x870, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xf00000e4, 0xf947e884, 0x2a0003e3, 0x90000002, 0x52800041, 0x91256042, 0xf9400080, 0x17ffffb5] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x870) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.Stderr.Say
end
