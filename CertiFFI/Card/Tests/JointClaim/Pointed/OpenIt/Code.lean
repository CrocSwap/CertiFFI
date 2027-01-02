/- Written by tools/open_door/listing.py. Do not edit.
Function open_it of the program file with sha256
c0a34fb23bbde9d76fde64fa990b6ebce551fb54f280880ce798df3afecc1585.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x494  0xf00000e1  .adrp ⟨3, 7, 1⟩
     1 0x498  0xf947f021  .ldrU ⟨1, 508, 1, 1⟩
     2 0x49c  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     3 0x4a0  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     4 0x4a4  0xf9400021  .ldrU ⟨1, 0, 1, 1⟩
     5 0x4a8  0xf9400421  .ldrU ⟨1, 1, 1, 1⟩
     6 0x4ac  0xf9400421  .ldrU ⟨1, 1, 1, 1⟩
     7 0x4b0  0xd63f0020  .blr ⟨1⟩
     8 0x4b4  0x91000400  .addImm ⟨1, 0, 0, 1, 0⟩
     9 0x4b8  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
    10 0x4bc  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Pointed.OpenIt
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨3, 7, 1⟩
  | 1 => .ldrU ⟨1, 508, 1, 1⟩
  | 2 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 3 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 4 => .ldrU ⟨1, 0, 1, 1⟩
  | 5 => .ldrU ⟨1, 1, 1, 1⟩
  | 6 => .ldrU ⟨1, 1, 1, 1⟩
  | 7 => .blr ⟨1⟩
  | 8 => .addImm ⟨1, 0, 0, 1, 0⟩
  | 9 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 11
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 1 then 8 else if i = 2 then 16 else if i = 4 then 8 else if i = 5 then 8 else if i = 6 then 8 else if i = 9 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x494, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xf00000e1, 0xf947f021, 0xa9bf7bfd, 0x910003fd, 0xf9400021, 0xf9400421, 0xf9400421, 0xd63f0020, 0x91000400, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x494) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.Pointed.OpenIt
end
