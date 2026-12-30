/- Written by tools/open_door/listing.py. Do not edit.
Function set_text of the program file with sha256
57d6c7d89d498fdeca2dab04f772c6c811a6f049b9492558750d22f2a0f1aaf3.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x310  0xa9bd7bfd  .stpPre ⟨1, 122, 30, 31, 29⟩
     1 0x314  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x318  0xa90153f3  .stp ⟨1, 2, 20, 31, 19⟩
     3 0x31c  0xaa0103f3  .orr ⟨1, 0, 1, 0, 31, 19⟩
     4 0x320  0xaa0203e1  .orr ⟨1, 0, 2, 0, 31, 1⟩
     5 0x324  0xa9025bf5  .stp ⟨1, 4, 22, 31, 21⟩
     6 0x328  0xaa0203f6  .orr ⟨1, 0, 2, 0, 31, 22⟩
     7 0x32c  0xaa0003f5  .orr ⟨1, 0, 0, 0, 31, 21⟩
     8 0x330  0xf9400262  .ldrU ⟨1, 0, 19, 2⟩
     9 0x334  0xaa1303e0  .orr ⟨1, 0, 19, 0, 31, 0⟩
    10 0x338  0xd63f0040  .blr ⟨2⟩
    11 0x33c  0xb40001a0  .cbz ⟨1, 13, 0⟩
    12 0x340  0x3900001f  .strbU ⟨0, 0, 31⟩
    13 0x344  0xaa0003f4  .orr ⟨1, 0, 0, 0, 31, 20⟩
    14 0x348  0xaa1303e0  .orr ⟨1, 0, 19, 0, 31, 0⟩
    15 0x34c  0xf94002a1  .ldrU ⟨1, 0, 21, 1⟩
    16 0x350  0xf9400662  .ldrU ⟨1, 1, 19, 2⟩
    17 0x354  0xd63f0040  .blr ⟨2⟩
    18 0x358  0xa9005ab4  .stp ⟨1, 0, 22, 21, 20⟩
    19 0x35c  0x52800020  .movz ⟨0, 0, 1, 0⟩
    20 0x360  0xa94153f3  .ldp ⟨1, 2, 20, 31, 19⟩
    21 0x364  0xa9425bf5  .ldp ⟨1, 4, 22, 31, 21⟩
    22 0x368  0xa8c37bfd  .ldpPost ⟨1, 6, 30, 31, 29⟩
    23 0x36c  0xd65f03c0  .ret ⟨30⟩
    24 0x370  0xa94153f3  .ldp ⟨1, 2, 20, 31, 19⟩
    25 0x374  0x52800000  .movz ⟨0, 0, 0, 0⟩
    26 0x378  0xa9425bf5  .ldp ⟨1, 4, 22, 31, 21⟩
    27 0x37c  0xa8c37bfd  .ldpPost ⟨1, 6, 30, 31, 29⟩
    28 0x380  0xd65f03c0  .ret ⟨30⟩
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Anywhere

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.SetText
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 122, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .orr ⟨1, 0, 1, 0, 31, 19⟩
  | 4 => .orr ⟨1, 0, 2, 0, 31, 1⟩
  | 5 => .stp ⟨1, 4, 22, 31, 21⟩
  | 6 => .orr ⟨1, 0, 2, 0, 31, 22⟩
  | 7 => .orr ⟨1, 0, 0, 0, 31, 21⟩
  | 8 => .ldrU ⟨1, 0, 19, 2⟩
  | 9 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 10 => .blr ⟨2⟩
  | 11 => .cbz ⟨1, 13, 0⟩
  | 12 => .strbU ⟨0, 0, 31⟩
  | 13 => .orr ⟨1, 0, 0, 0, 31, 20⟩
  | 14 => .orr ⟨1, 0, 19, 0, 31, 0⟩
  | 15 => .ldrU ⟨1, 0, 21, 1⟩
  | 16 => .ldrU ⟨1, 1, 19, 2⟩
  | 17 => .blr ⟨2⟩
  | 18 => .stp ⟨1, 0, 22, 21, 20⟩
  | 19 => .movz ⟨0, 0, 1, 0⟩
  | 20 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 21 => .ldp ⟨1, 4, 22, 31, 21⟩
  | 22 => .ldpPost ⟨1, 6, 30, 31, 29⟩
  | 23 => .ret ⟨30⟩
  | 24 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 25 => .movz ⟨0, 0, 0, 0⟩
  | 26 => .ldp ⟨1, 4, 22, 31, 21⟩
  | 27 => .ldpPost ⟨1, 6, 30, 31, 29⟩
  | _ => .ret ⟨30⟩

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 29
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 5 then 8 else if i = 8 then 8 else if i = 15 then 8 else if i = 16 then 8 else if i = 18 then 8 else if i = 20 then 8 else if i = 21 then 8 else if i = 22 then 8 else if i = 24 then 8 else if i = 26 then 8 else if i = 27 then 8 else 1

/-- What the claim texts call the code of the function. Linux moves the whole file by `base`. -/
def code (base : BitVec 64) : Claim.Code := ⟨base + 0x310, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xaa0103f3, 0xaa0203e1, 0xa9025bf5, 0xaa0203f6, 0xaa0003f5, 0xf9400262, 0xaa1303e0, 0xd63f0040, 0xb40001a0, 0x3900001f, 0xaa0003f4, 0xaa1303e0, 0xf94002a1, 0xf9400662, 0xd63f0040, 0xa9005ab4, 0x52800020, 0xa94153f3, 0xa9425bf5, 0xa8c37bfd, 0xd65f03c0, 0xa94153f3, 0x52800000, 0xa9425bf5, 0xa8c37bfd, 0xd65f03c0] := by
  decide +kernel

theorem aligned (base : BitVec 64) : (code base).aligned = true :=
  (by decide +kernel : ((List.range listing.count).all fun i => width i == Claim.align (listing.op i)) = true)

/-- An access plan that fits this function alone. -/
def accessPlan (base : BitVec 64) := Layout.plan (fun _ => (code base).pc) (fun _ => width) [listing]

theorem loaded {E : Env} {base : BitVec 64} (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54)
    (h : ∀ i < listing.count, E.code (Layout.pc (code base).pc listing i) (listing.words i)) :
    Layout.Placed (accessPlan base) E (code base).pc listing width :=
  Layout.placed_moved (address := 0x310) (by decide +kernel) page low h (by decide +kernel)

end CertiFFI.Card.Tests.SetText
end
