/- Written by tools/open_door/listing.py. Do not edit.
Function more of the program file with sha256
6aa011ba07254f3592051727e3d77dcc65464c7e9f308e13e1657a128afaef84.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x640  0xa9bf7bfd  .stpPre ⟨1, 126, 30, 31, 29⟩
     1 0x644  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x648  0x97ffffb2  .bl 67108786
     3 0x64c  0x91000400  .addImm ⟨1, 0, 0, 1, 0⟩
     4 0x650  0xa8c17bfd  .ldpPost ⟨1, 2, 30, 31, 29⟩
     5 0x654  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.CallVisible.More
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 126, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .bl 67108786
  | 3 => .addImm ⟨1, 0, 0, 1, 0⟩
  | 4 => .ldpPost ⟨1, 2, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 6
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 4 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x640, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bf7bfd, 0x910003fd, 0x97ffffb2, 0x91000400, 0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x640) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.CallVisible.More
end
