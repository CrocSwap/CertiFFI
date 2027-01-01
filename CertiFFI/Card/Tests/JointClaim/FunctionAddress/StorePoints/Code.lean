/- Written by tools/open_door/listing.py. Do not edit.
Function store of the program file with sha256
4cd18e876c02a9bae85ce6ef9b21ade60ec5d160c73556ef0ff63e333ae4817d.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x5f0  0x90000001  .adrp ⟨0, 0, 1⟩
     1 0x5f4  0x91170021  .addImm ⟨1, 1, 1, 1472, 0⟩
     2 0x5f8  0xf9000401  .strU ⟨1, 1, 0, 1⟩
     3 0x5fc  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.FunctionAddress.StorePoints
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨0, 0, 1⟩
  | 1 => .addImm ⟨1, 1, 1, 1472, 0⟩
  | 2 => .strU ⟨1, 1, 0, 1⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 4
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 2 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x5f0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0x90000001, 0x91170021, 0xf9000401, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x5f0) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.FunctionAddress.StorePoints
end
