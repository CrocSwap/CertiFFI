/- Written by tools/open_door/listing.py. Do not edit.
Function setting_value of the program file with sha256
faa941fddfbf0bbd8cf70f0234fb2a6c07ee5d6fbdd5653e8d837f4df440baac.
Nothing in this file proves that the program file holds these words. Compare them with the file.

  word address  instruction
     0 0x100007f0  0xa9be7bfd  .stpPre ⟨1, 124, 30, 31, 29⟩
     1 0x100007f4  0x910003fd  .addImm ⟨1, 29, 31, 0, 0⟩
     2 0x100007f8  0xa90153f3  .stp ⟨1, 2, 20, 31, 19⟩
     3 0x100007fc  0xaa0003f3  .orr ⟨1, 0, 0, 0, 31, 19⟩
     4 0x10000800  0xf9400000  .ldrU ⟨1, 0, 0, 0⟩
     5 0x10000804  0xb4000180  .cbz ⟨1, 12, 0⟩
     6 0x10000808  0xaa0103f4  .orr ⟨1, 0, 1, 0, 31, 20⟩
     7 0x1000080c  0x14000003  .jump 3
     8 0x10000810  0xf8410e60  .ldrPre ⟨1, 16, 19, 0⟩
     9 0x10000814  0xb40000a0  .cbz ⟨1, 5, 0⟩
    10 0x10000818  0xaa1403e1  .orr ⟨1, 0, 20, 0, 31, 1⟩
    11 0x1000081c  0x94002019  .bl 8217
    12 0x10000820  0x35ffff80  .cbnz ⟨0, 524284, 0⟩
    13 0x10000824  0xf9400660  .ldrU ⟨1, 1, 19, 0⟩
    14 0x10000828  0xa94153f3  .ldp ⟨1, 2, 20, 31, 19⟩
    15 0x1000082c  0xa8c27bfd  .ldpPost ⟨1, 4, 30, 31, 29⟩
    16 0x10000830  0xd65f03c0  .ret ⟨30⟩
    17 0x10000834  0xd2800000  .movz ⟨1, 0, 0, 0⟩
    18 0x10000838  0x17fffffc  .jump 67108860
-/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Claim

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.SettingValue
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
set_option autoImplicit false
set_option maxRecDepth 16000

def ops : Nat → Listing.Op
  | 0 => .stpPre ⟨1, 124, 30, 31, 29⟩
  | 1 => .addImm ⟨1, 29, 31, 0, 0⟩
  | 2 => .stp ⟨1, 2, 20, 31, 19⟩
  | 3 => .orr ⟨1, 0, 0, 0, 31, 19⟩
  | 4 => .ldrU ⟨1, 0, 0, 0⟩
  | 5 => .cbz ⟨1, 12, 0⟩
  | 6 => .orr ⟨1, 0, 1, 0, 31, 20⟩
  | 7 => .jump 3
  | 8 => .ldrPre ⟨1, 16, 19, 0⟩
  | 9 => .cbz ⟨1, 5, 0⟩
  | 10 => .orr ⟨1, 0, 20, 0, 31, 1⟩
  | 11 => .bl 8217
  | 12 => .cbnz ⟨0, 524284, 0⟩
  | 13 => .ldrU ⟨1, 1, 19, 0⟩
  | 14 => .ldp ⟨1, 2, 20, 31, 19⟩
  | 15 => .ldpPost ⟨1, 4, 30, 31, 29⟩
  | 16 => .ret ⟨30⟩
  | 17 => .movz ⟨1, 0, 0, 0⟩
  | _ => .jump 67108860

/-- The instructions, in the order of their addresses. -/
def listing : Listing.Text where
  entry := 0
  count := 19
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

/-- The alignment of each access to data, in bytes. -/
def width (i : Nat) : Nat := if i = 0 then 16 else if i = 2 then 8 else if i = 4 then 8 else if i = 8 then 8 else if i = 13 then 8 else if i = 14 then 8 else if i = 15 then 8 else 1

/-- What the claim texts call the code of the function. -/
def code : Claim.Code := ⟨0x100007f0, listing, width⟩

/-- The instructions above are these words. -/
theorem words : (List.range listing.count).map listing.words = [0xa9be7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xf9400000, 0xb4000180, 0xaa0103f4, 0x14000003, 0xf8410e60, 0xb40000a0, 0xaa1403e1, 0x94002019, 0x35ffff80, 0xf9400660, 0xa94153f3, 0xa8c27bfd, 0xd65f03c0, 0xd2800000, 0x17fffffc] := by
  decide +kernel

theorem aligned : code.aligned = true := by decide +kernel

/-- An access plan that fits this function alone. -/
def accessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]

theorem loaded {E : Env} (h : ∀ i < listing.count, E.code (Layout.pc code.pc listing i) (listing.words i)) :
    Layout.Placed accessPlan E code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width)
    (ts := [listing]) (by decide +kernel) (by simp) h (by decide +kernel)

end CertiFFI.Card.Tests.SettingValue
end
