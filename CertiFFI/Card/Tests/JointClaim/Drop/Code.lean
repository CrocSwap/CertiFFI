/- Written by tools/open_door/listing.py. Do not edit.
Function drop of the program file with sha256
231859274e9435ef09c41057cb3667abb14b9f7dbf7b6dc18c9df2dc1cc86321.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x560  0xf9400400  .ldrU ⟨1, 1, 0, 0⟩
     1 0x564  0xaa0103f0  .orr ⟨1, 0, 1, 0, 31, 16⟩
     2 0x568  0xd61f0200  .br ⟨16⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Drop
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .ldrU ⟨1, 1, 0, 0⟩
  | 1 => .orr ⟨1, 0, 1, 0, 31, 16⟩
  | _ => .br ⟨16⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 3
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x560, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xf9400400, 0xaa0103f0, 0xd61f0200] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x560) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.Drop
end
