/- Written by tools/open_door/listing.py. Do not edit.
Function run of the program file with sha256
fc9ac13a4b9ff994edbec2c9773a42de4daac1a702d4789aa6f28d1e8c18eb43.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x220  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x224  0x90000101  .adrp ⟨0, 8, 1⟩
     2 0x228  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     3 0x22c  0xf9400021  .ldrU ⟨1, 0, 1, 1⟩
     4 0x230  0xd63f0020  .blr ⟨1⟩
     5 0x234  0x11000400  .addImm ⟨0, 0, 0, 1, 0⟩
     6 0x238  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
     7 0x23c  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Hook
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .adrp ⟨0, 8, 1⟩
  | 2 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 3 => .ldrU ⟨1, 0, 1, 1⟩
  | 4 => .blr ⟨1⟩
  | 5 => .addImm ⟨0, 0, 0, 1, 0⟩
  | 6 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 8
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 3 then 8 else if i = 6 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x220, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x90000101, 0x910003fd, 0xf9400021, 0xd63f0020, 0x11000400, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x220) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.Hook
end
