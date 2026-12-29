/- Written by tools/open_door/listing.py. Do not edit.
Function record_size of the program file with sha256
734ca5cc253a63ba276b9983d275303f88bed465e762237abdd44a298480e9d1.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x7a0  0x79400000  .ldrhU ⟨0, 0, 0⟩
     1 0x7a4  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.RecordNumber.Size
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .ldrhU ⟨0, 0, 0⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 2
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (_ : Nat) : Nat := 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x7a0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0x79400000, 0xd65f03c0] := by
  decide +kernel

/-- Nothing is said about the alignment of the loads and stores at the instructions [0]. Every other access has the
alignment of the library, so `code.aligned` does not hold. -/
theorem aligned_except : ((List.range listing.count).all fun i =>
    if i ∈ [0] then width i == 1 else width i == Claim.align (ops i)) = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x7a0) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.RecordNumber.Size
end
