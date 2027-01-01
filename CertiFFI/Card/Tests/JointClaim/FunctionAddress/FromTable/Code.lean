/- Written by tools/open_door/listing.py. Do not edit.
Function from_table of the program file with sha256
4fec93515dcb8e5dcbb60fd07eaeb7a79d72207019326bcfca99bef55f2dc44c.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x10050  0xf00000e0  .adrp ⟨3, 7, 0⟩
     1 0x10054  0xf9476400  .ldrU ⟨1, 473, 0, 0⟩
     2 0x10058  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.FunctionAddress.FromTable
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨3, 7, 0⟩
  | 1 => .ldrU ⟨1, 473, 0, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 3
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 1 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x10050, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xf00000e0, 0xf9476400, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x10050) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.FunctionAddress.FromTable
end
