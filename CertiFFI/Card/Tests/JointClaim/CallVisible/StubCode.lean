-- A person chose the range for twice_stub from 0x510 up to but not including 0x520 (16 bytes). No source file was used. This script has read all four instructions: they are the linker's stub for twice, a function of this file.
/- Written by tools/open_door/listing.py. Do not edit.
Function twice_stub of the program file with sha256
6aa011ba07254f3592051727e3d77dcc65464c7e9f308e13e1657a128afaef84.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x510  0xf00000f0  .adrp ⟨3, 7, 16⟩
     1 0x514  0xf947e211  .ldrU ⟨1, 504, 16, 17⟩
     2 0x518  0x913f0210  .addImm ⟨1, 16, 16, 4032, 0⟩
     3 0x51c  0xd61f0220  .br ⟨17⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.CallVisible.TwiceStub
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .adrp ⟨3, 7, 16⟩
  | 1 => .ldrU ⟨1, 504, 16, 17⟩
  | 2 => .addImm ⟨1, 16, 16, 4032, 0⟩
  | _ => .br ⟨17⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 4
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 1 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x510, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xf00000f0, 0xf947e211, 0x913f0210, 0xd61f0220] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x510) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.CallVisible.TwiceStub
end
