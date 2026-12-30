/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.SecondPiece.Code
/-! `void second_piece(const struct piece *p, unsigned char *out)` of second_piece.c: the first byte of the second piece, or 0 if that piece is empty. Our own example for BUFFERS BEHIND A FIELD of each struct in a function that also WRITES: `out` lies apart from the structs and from every buffer. No assumed function, no stack. -/
noncomputable section
namespace CertiFFI.Card.Tests.SecondPiece
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
/-- x0: two times `struct piece`, 16 bytes: `data` at 0, `len` at 8. Each has a buffer of `len` bytes at `data`; with `len` 0 the pointer may be anything. -/
abbrev pieces : StructArray :=
  { first := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, count := .is (.fixed 2), buffers := [{ pointer := 0, count := (8, 8) }] }
/-- x1: one byte that the function writes. What stood there before doesn't matter. -/
abbrev out : ArrayArg := ⟨1, .reg 1, .fixed 1, .fill⟩
abbrev headerOf (code : Claim.Code) : Header := { code := fun _ => code, arrays := [out], structs := [pieces], free18 := true, kept := 18, answer := .void }
abbrev header : Header := headerOf CertiFFI.Card.Tests.SecondPiece.code
/-- The first byte of piece `i`, 0 if there is none. -/
def firstOf (ps : List (StructRow pieces)) (i : Nat) : BitVec 8 := match ps[i]? with | some p => (match p.buffers with | [some (b :: _)] => b | _ => 0) | none => 0
def value (_ : header.Seen) (m : header.Held) : End header := .returns ⟨(), (), ⟨(), ([firstOf m.structs.1 1], ()), (), (), ((), ()), ()⟩, []⟩
/-- No further condition. -/
abbrev allowed (_ : header.Seen) (_ : header.Held) : Prop := True
theorem sound : header.sound 0 = true := by decide +kernel
def Statement : Prop := CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] [] allowed (fun _ _ => 0) 0 none (fun _ => exactly value)
end CertiFFI.Card.Tests.SecondPiece
end
