/- Written by tools/open_door/listing.py. Do not edit.
Function which of the program file with sha256
48451be3f3cc2c1877fb21510c2f977a1c6b555162b3869709d4c4990278506d.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x890  0x340000a0  .cbz ⟨0, 5, 0⟩
     1 0x894  0xf00000e0  .adrp ⟨3, 7, 0⟩
     2 0x898  0xf947e800  .ldrU ⟨1, 506, 0, 0⟩
     3 0x89c  0xf9400000  .ldrU ⟨1, 0, 0, 0⟩
     4 0x8a0  0xd65f03c0  .ret ⟨30⟩
     5 0x8a4  0xf00000e0  .adrp ⟨3, 7, 0⟩
     6 0x8a8  0xf947f000  .ldrU ⟨1, 508, 0, 0⟩
     7 0x8ac  0xf9400000  .ldrU ⟨1, 0, 0, 0⟩
     8 0x8b0  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Stderr.Which
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .cbz ⟨0, 5, 0⟩
  | 1 => .adrp ⟨3, 7, 0⟩
  | 2 => .ldrU ⟨1, 506, 0, 0⟩
  | 3 => .ldrU ⟨1, 0, 0, 0⟩
  | 4 => .ret ⟨30⟩
  | 5 => .adrp ⟨3, 7, 0⟩
  | 6 => .ldrU ⟨1, 508, 0, 0⟩
  | 7 => .ldrU ⟨1, 0, 0, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 9
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 2 then 8 else if i = 3 then 8 else if i = 6 then 8 else if i = 7 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x890, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0x340000a0, 0xf00000e0, 0xf947e800, 0xf9400000, 0xd65f03c0, 0xf00000e0, 0xf947f000, 0xf9400000, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x890) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.Stderr.Which
end
